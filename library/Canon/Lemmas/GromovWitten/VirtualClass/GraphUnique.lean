/-
Two stable maps glued along graphs are isomorphic if and only if the polar maps at the vertices are.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.RenumberedPlaces
import Canon.Lemmas.GromovWitten.VirtualClass.GraphMap
import Canon.Lemmas.GromovWitten.VirtualClass.PartsIso

/-!
# Uniqueness of gluing along a graph

The graph of a stable map that is glued from polar maps is determined by the map, up to a
renumbering, and so are the polar maps and their roots, up to isomorphisms and roots of unity.

## Main results

* `GromovWitten.IsGraphGlued.eq_of_equiv`
* `GromovWitten.IsGraphGlued.exists_isRootIso`, `GromovWitten.IsGraphGlued.exists_isMapIso`: the
  isomorphisms of the polar maps in an isomorphism of the stable maps.
* `GromovWitten.IsGraphGlued.equiv_iff`
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane GromovWitten.FixedMaps
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten

variable {g d a b e a' b' e' : ℕ} {Γ : FixedGraph g d 0 a b e}

/-- The node pairs are as many as the nodes. -/
theorem ncard_nodePairs {n : ℕ} (C : NodalCurve n) : C.nodePairs.ncard = C.nodes := by
  have h : Injective fun k => s((C.node k).1, (C.node k).2) := fun k l h => by
    rcases Sym2.eq_iff.1 h with h | h
    · exact congrArg Prod.fst (C.injective_branch (a₁ := (k, false)) (a₂ := (l, false)) h.1)
    · exact congrArg Prod.fst (C.injective_branch (a₁ := (k, false)) (a₂ := (l, true)) h.1)
  rw [NodalCurve.nodePairs, ← Nat.card_coe_set_eq, Nat.card_range_of_injective h, Nat.card_fin]

/-- Isomorphic stable polar maps have the same genus. -/
theorem PolarMap.IsStable.genus_unique {n n' : ℕ} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ}
    {P : PolarMap μ} {P' : PolarMap μ'} {g g' : ℕ} (h : P.IsStable g) (h' : P'.IsStable g')
    {c : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier}
    (hc : Sym2.map c.toEquiv '' P.curve.nodePairs = P'.curve.nodePairs) : g = g' := by
  have := finite_connectedComponents P.curve.carrier
  obtain ⟨h1, h2⟩ := sum_genus_and_card_of_partition (ι := Unit) (X := fun _ => P.curve.carrier)
    (i := fun _ => c.toEquiv) (fun _ => (Homeomorph.mk c.toEquiv c.mdifferentiable_toFun.continuous
      c.mdifferentiable_invFun.continuous).isOpenEmbedding)
    ⟨fun p q h => Sigma.ext rfl (heq_of_eq (c.toEquiv.injective h)), fun y =>
      ⟨⟨(), c.toEquiv.symm y⟩, c.toEquiv.apply_symm_apply y⟩⟩
  have h3 := h.genus_eq
  have h4 := h'.genus_eq
  rw [← ncard_nodePairs, ← hc, ncard_image_of_injective _ (Sym2.map.injective c.toEquiv.injective),
    ncard_nodePairs] at h4
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1 h2
  omega

/-- The edge at the new place of an edge. -/
theorem slotEdge_place {Γ' : FixedGraph g d 0 a b e}
    {ρ : Renumbering a b e} (hρ : IsRenumbering ρ Γ ![] Γ' ![]) (v : Fin a ⊕ Fin b)
    (i : Fin (slots Γ ![] v).length) :
    slotEdge Γ' (ρ.vertex v) (hρ.place v i) = ρ.2.2 (slotEdge Γ v i) := by
  have h := hρ.getElem_slots_place v i
  rw [getElem_slots, getElem_slots] at h
  exact congrArg Prod.fst (Sum.inl_injective h)

/-- The root of unity at a place of a vertex: that of the edge for a vertex over `0`, and its
inverse for a vertex over `∞`. -/
def placeRoot (Γ : FixedGraph g d 0 a b e) (ζ : Fin e → ℂ) (v : Fin a ⊕ Fin b)
    (x : Fin (slots Γ ![] v).length) : ℂ :=
  bif v.isRight then (ζ (slotEdge Γ v x))⁻¹ else ζ (slotEdge Γ v x)

section

variable {Γ' : FixedGraph g d 0 a' b' e'} {f f' : StableMap g 0 d}
  {P : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i}
  {P' : ∀ v, PolarMap fun i : Fin (slots Γ' ![] v).length => placeDegree Γ' v i} {R : ℝ}
  (hR : 1 < R) {D : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P v).curve.carrier}
  {D' : ∀ v, Fin (slots Γ' ![] v).length → ℂ → (P' v).curve.carrier}
  (hD : ∀ v, (P v).IsRoots R (D v)) (hD' : ∀ v, (P' v).IsRoots R (D' v))
  (hP : ∀ v, (P v).IsStable (Γ.genus v)) (hP' : ∀ v, (P' v).IsStable (Γ'.genus v))
  {j : ∀ v, (P v).curve.carrier → f.curve.carrier}
  {j' : ∀ v, (P' v).curve.carrier → f'.curve.carrier} (h : IsGraphGlued Γ f P R D j)
  (h' : IsGraphGlued Γ' f' P' R D' j')

include hR hD hD' hP hP' h h'

/-- The graphs of isomorphic maps have the same numbers of vertices and edges. -/
theorem IsGraphGlued.eq_of_equiv (hf : f ≈ f') : a = a' ∧ b = b' ∧ e = e' := by
  obtain ⟨c, hc⟩ := equiv_iff_exists_isMapIso.1 hf
  obtain ⟨κ, -, ρ, ρ', -⟩ := IsGlued.exists_parts (fun v => (hP (.inl v)).connected)
    (fun v => (hP (.inr v)).connected) (fun v => (hP' (.inl v)).connected)
    (fun v => (hP' (.inr v)).connected) hR (fun v => hD (.inl v)) (fun v => hD (.inr v))
    (fun v => hD' (.inl v)) (fun v => hD' (.inr v)) (IsGlued.comp_isMapIso h hc) h'
  exact ⟨Fin.equiv_iff_eq.1 ⟨ρ⟩, Fin.equiv_iff_eq.1 ⟨ρ'⟩, Fin.equiv_iff_eq.1 ⟨κ⟩⟩

end

section

variable {Γ' : FixedGraph g d 0 a b e} {f f' : StableMap g 0 d}
  {P : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i}
  {P' : ∀ v, PolarMap fun i : Fin (slots Γ' ![] v).length => placeDegree Γ' v i} {R : ℝ}
  (hR : 1 < R) {D : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P v).curve.carrier}
  {D' : ∀ v, Fin (slots Γ' ![] v).length → ℂ → (P' v).curve.carrier}
  (hD : ∀ v, (P v).IsRoots R (D v)) (hD' : ∀ v, (P' v).IsRoots R (D' v))
  (hP : ∀ v, (P v).IsStable (Γ.genus v)) (hP' : ∀ v, (P' v).IsStable (Γ'.genus v))
  {j : ∀ v, (P v).curve.carrier → f.curve.carrier}
  {j' : ∀ v, (P' v).curve.carrier → f'.curve.carrier} (h : IsGraphGlued Γ f P R D j)
  (h' : IsGraphGlued Γ' f' P' R D' j')

include hR hD hD' hP hP' h h'

/-- **The graph and its polar maps are unique.**  An isomorphism of two stable maps that are glued
along graphs comes from a renumbering `ρ` that carries one graph to the other and from isomorphisms
of the polar maps at the vertices.  These take the roots to each other up to roots of unity, inverse
to each other at the two ends of every edge. -/
theorem IsGraphGlued.exists_isRootIso
    {c : RiemannSurface.Biholomorph f.curve.carrier f'.curve.carrier}
    (hc : IsMapIso f.toFun f'.toFun c) : ∃ (ρ : Renumbering a b e)
    (hρ : IsRenumbering ρ Γ ![] Γ' ![]) (ζ : Fin e → ℂ), (∀ k, ζ k ^ (Γ.degree k : ℕ) = 1) ∧
      ∀ v, ∃ i, IsRootIso (P v) (P' (ρ.vertex v)) R (D v) (D' (ρ.vertex v)) (hρ.place v)
        (placeRoot Γ ζ v) i ∧ ∀ x, (P v).toFun x ∈ sphereDisc R →
          j' (ρ.vertex v) (i.toEquiv x) = c.toEquiv (j v x) := by
  obtain ⟨κ, ζ, ρ, ρ', hκ, hζ, hl, hr⟩ := IsGlued.exists_parts (fun v => (hP (.inl v)).connected)
    (fun v => (hP (.inr v)).connected) (fun v => (hP' (.inl v)).connected)
    (fun v => (hP' (.inr v)).connected) hR (fun v => hD (.inl v)) (fun v => hD (.inr v))
    (fun v => hD' (.inl v)) (fun v => hD' (.inr v)) (IsGlued.comp_isMapIso h hc) h'
  have h1 : ∀ v, ∃ s : Fin (slots Γ ![] v).length ≃
      Fin (slots Γ' ![] (Renumbering.vertex (ρ, ρ', κ) v)).length,
        (∀ x, slotEdge Γ' (Renumbering.vertex (ρ, ρ', κ) v) (s x) = κ (slotEdge Γ v x)) ∧
          ∃ i, IsRootIso (P v) (P' (Renumbering.vertex (ρ, ρ', κ) v)) R (D v)
            (D' (Renumbering.vertex (ρ, ρ', κ) v)) s (placeRoot Γ ζ v) i ∧
              ∀ x, (P v).toFun x ∈ sphereDisc R →
                j' (Renumbering.vertex (ρ, ρ', κ) v) (i.toEquiv x) = c.toEquiv (j v x) := by
    rintro (v | v)
    · exact (hl v).imp fun s h => h.imp_left fun h x => (h x).symm
    · exact (hr v).imp fun s h => h.imp_left fun h x => (h x).symm
  have hρ : IsRenumbering (ρ, ρ', κ) Γ ![] Γ' ![] := by
    refine ⟨fun v => ?_, fun k => Fin.ext (hκ k), ?_⟩
    · obtain ⟨s, -, i, hi, -⟩ := h1 v
      exact Fin.ext ((hP v).genus_unique (hP' _) hi.isMapIso.1).symm
    · rintro (⟨k, _ | _⟩ | y)
      · obtain ⟨⟨v, x⟩, rfl⟩ := (leftSlots Γ).surjective k
        obtain ⟨s, hs, -⟩ := hl v
        change Sum.inl (Γ'.ends (κ (leftSlots Γ ⟨v, x⟩))).1 =
          Sum.inl (ρ (Γ.ends (leftSlots Γ ⟨v, x⟩)).1)
        rw [hs, ends_leftSlots, ends_leftSlots]
      · obtain ⟨⟨v, x⟩, rfl⟩ := (rightSlots Γ).surjective k
        obtain ⟨s, hs, -⟩ := hr v
        change Sum.inr (Γ'.ends (κ (rightSlots Γ ⟨v, x⟩))).2 =
          Sum.inr (ρ' (Γ.ends (rightSlots Γ ⟨v, x⟩)).2)
        rw [hs, ends_rightSlots, ends_rightSlots]
      · exact y.elim0
  refine ⟨(ρ, ρ', κ), hρ, ζ, hζ, fun v => ?_⟩
  obtain ⟨s, hs, hi⟩ := h1 v
  obtain rfl : hρ.place v = s := Equiv.ext fun x => hρ.place_eq_iff.2 (by
    rw [getElem_slots, getElem_slots, hs, Renumbering.isRight_vertex]
    rfl)
  exact hi

omit hD' hP hP' in
/-- Conversely such isomorphisms of the polar maps at the vertices form an isomorphism of the stable
maps. -/
theorem IsGraphGlued.exists_isMapIso {ρ : Renumbering a b e} (hρ : IsRenumbering ρ Γ ![] Γ' ![])
    {ζ : Fin e → ℂ} (hζ : ∀ k, ζ k ^ (Γ.degree k : ℕ) = 1)
    {i : ∀ v, RiemannSurface.Biholomorph (P v).curve.carrier (P' (ρ.vertex v)).curve.carrier}
    (hi : ∀ v, IsRootIso (P v) (P' (ρ.vertex v)) R (D v) (D' (ρ.vertex v)) (hρ.place v)
      (placeRoot Γ ζ v) (i v)) : ∃ c, IsMapIso f.toFun f'.toFun c ∧
        ∀ v x, (P v).toFun x ∈ sphereDisc R →
          c.toEquiv (j v x) = j' (ρ.vertex v) ((i v).toEquiv x) := by
  obtain ⟨x, hx, hxi⟩ := exists_isRootIso_sum (ν := fun k => (Γ.degree k : ℕ))
    (ν' := fun k => (Γ'.degree k : ℕ)) (hσ := degree_leftSlots Γ)
    (hσ' := degree_leftSlots Γ') (D := fun v => D (.inl v)) (D' := fun v => D' (.inl v))
    (τ := ρ.2.2) (ζ := ζ) (ρ := ρ.1) (s := fun v => hρ.place (.inl v))
    (c := fun v => i (.inl v)) (fun v i => (slotEdge_place hρ (.inl v) i).symm)
    fun v => hi (.inl v)
  obtain ⟨y, hy, hyi⟩ := exists_isRootIso_sum (ν := fun k => (Γ.degree k : ℕ))
    (ν' := fun k => (Γ'.degree k : ℕ)) (hσ := degree_rightSlots Γ)
    (hσ' := degree_rightSlots Γ') (D := fun v => D (.inr v)) (D' := fun v => D' (.inr v))
    (τ := ρ.2.2) (ζ := fun k => (ζ k)⁻¹) (ρ := ρ.2.1) (s := fun v => hρ.place (.inr v))
    (c := fun v => i (.inr v)) (fun v i => (slotEdge_place hρ (.inr v) i).symm)
    fun v => hi (.inr v)
  obtain ⟨c, hc, hcx, hcy⟩ := IsGlued.exists_isMapIso hR
    (PolarMap.isRoots_sum _ fun v => hD (.inl v)) (PolarMap.isRoots_sum _ fun v => hD (.inr v)) h
    (IsGlued.comp_isRootIso h' (fun k => congrArg Fin.val (hρ.degree k)) hζ
      (fun k => Γ.degree_pos k) hx hy)
  refine ⟨c, hc, ?_⟩
  rintro (v | v) z hz
  · refine (hcx ⟨v, z⟩ hz).trans ?_
    exact congrArg (fun p => j' (.inl p.1) p.2) (hxi v z)
  · refine (hcy ⟨v, z⟩ hz).trans ?_
    exact congrArg (fun p => j' (.inr p.1) p.2) (hyi v z)

/-- Two stable maps that are glued along graphs are isomorphic if and only if a renumbering carries
one graph to the other and the polar maps at the vertices are isomorphic, by isomorphisms that take
the roots to each other up to roots of unity. -/
theorem IsGraphGlued.equiv_iff : f ≈ f' ↔ ∃ (ρ : Renumbering a b e)
    (hρ : IsRenumbering ρ Γ ![] Γ' ![]) (ζ : Fin e → ℂ), (∀ k, ζ k ^ (Γ.degree k : ℕ) = 1) ∧
      ∀ v, ∃ c, IsRootIso (P v) (P' (ρ.vertex v)) R (D v) (D' (ρ.vertex v)) (hρ.place v)
        (placeRoot Γ ζ v) c := by
  rw [equiv_iff_exists_isMapIso]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨ρ, hρ, ζ, hζ, hi⟩ := h.exists_isRootIso hR hD hD' hP hP' h' hc
    exact ⟨ρ, hρ, ζ, hζ, fun v => (hi v).imp fun _ => And.left⟩
  · rintro ⟨ρ, hρ, ζ, hζ, hi⟩
    choose i hi using hi
    obtain ⟨c, hc, -⟩ := h.exists_isMapIso hR hD h' hρ hζ hi
    exact ⟨c, hc⟩

end

end GromovWitten
