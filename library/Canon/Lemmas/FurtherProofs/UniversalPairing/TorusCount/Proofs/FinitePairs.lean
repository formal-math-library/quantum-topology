/-
Finitely many bare tori and pairs of fibre classes of the group of a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.ClosedUnion
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Sets

/-!
# Finitely many bare tori and pairs of fibre classes

A group acts on a tree of tori whose vertices are hyperbolic, Seifert or Klein, no two neighbours
Klein.  The bare tori are groups of edges.  Two fibre classes with commuting members have members in
the group of one edge, and there are finitely many fibre classes at an edge.  So there are finitely
many bare tori and finitely many pairs of fibre classes up to conjugation.

## Main results

* `UniversalPairing.IsTorusTree.finite_isBareTorus`: the bare tori.
* `UniversalPairing.IsTorusTree.finite_fibrePairs`: the pairs of fibre classes.
* `UniversalPairing.IsToral.finite_tori`: both for a closed three-manifold.
-/

open MulAction BordismB

namespace UniversalPairing

attribute [local instance] conjSubgroup

variable {Γ V : Type*} [Group Γ] [MulAction Γ V] {T : SimpleGraph V}

/-- Objects at the edges of a tree of tori, finitely many at each edge. -/
theorem IsTorusTree.finite_image_orbit (hT : IsTorusTree Γ T) {Y : Type*} [MulAction Γ Y]
    {Z : Set Y} {F : V → V → Set Y} (hF : ∀ a b, T.Adj a b → (F a b).Finite)
    (hsmul : ∀ (g : Γ) a b, ∀ y ∈ F a b, g • y ∈ F (g • a) (g • b))
    (hZ : ∀ y ∈ Z, ∃ a b, T.Adj a b ∧ y ∈ F a b) : (orbit Γ '' Z).Finite := by
  obtain ⟨s, hs⟩ := hT.finite_edges
  have hfin : (⋃ e ∈ {e | e ∈ s ∧ T.Adj e.1 e.2}, F e.1 e.2).Finite :=
    (s.finite_toSet.subset fun e he => he.1).biUnion fun e he => hF _ _ he.2
  refine (hfin.image (orbit Γ)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨a, b, hab, hy⟩ := hZ y hy
  obtain ⟨g, hg⟩ := hs a b hab
  exact ⟨g • y, Set.mem_biUnion (x := (g • a, g • b)) ⟨hg, hT.smul_adj g hab⟩ (hsmul g a b y hy),
    orbit_smul g y⟩

variable (hT : IsTorusTree Γ T)
  (hV : ∀ v, IsLatticeVertex Γ T v ∨ (∃ t : Γ, IsSeifertVertex T v t) ∨ IsKleinVertex Γ T v)
  (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex Γ T v → ¬ IsKleinVertex Γ T w)
include hT hV hKK

/-- **Finitely many bare tori** up to conjugation. -/
theorem IsTorusTree.finite_isBareTorus : (orbit Γ '' {P : Subgroup Γ | IsBareTorus P}).Finite :=
  hT.finite_image_orbit (F := fun a b => {stabilizer Γ a ⊓ stabilizer Γ b})
    (fun _ _ _ => Set.finite_singleton _) (fun g a b y hy => by
      obtain rfl : y = _ := hy
      exact smul_inf_stabilizer g a b) fun P hP => by
    obtain ⟨a, b, hab, h⟩ := hT.exists_eq_of_isBareTorus hV hKK hP
    exact ⟨a, b, hab, h.symm⟩

/-- **Finitely many pairs of fibre classes** up to conjugation. -/
theorem IsTorusTree.finite_fibrePairs : (orbit Γ '' fibrePairs Γ).Finite := by
  let F : V → V → Set (PowerClass Γ) := fun a b =>
    {c | IsFibreClass c ∧ c.Meets (stabilizer Γ a ⊓ stabilizer Γ b)}
  have hsmul : ∀ (g : Γ) a b, ∀ c ∈ F a b, g • c ∈ F (g • a) (g • b) := fun g a b c hc => by
    obtain ⟨l, hl, e⟩ := hc.2
    refine ⟨hc.1.smul g, g * l * g⁻¹, ?_, by rw [← e, PowerClass.smul_mk]⟩
    rw [← smul_inf_stabilizer, mem_smul_subgroup]
    simpa [mul_assoc] using hl
  refine hT.finite_image_orbit (F := fun a b => F a b ×ˢ F a b) (fun a b hab => ?_)
    (fun g a b c hc => ⟨hsmul g a b _ hc.1, hsmul g a b _ hc.2⟩) fun c hc => ?_
  · have := (finite_fibres_meets hV hT hKK hab).subset (t := F a b) fun c hc =>
      ⟨(hT.isFibreClass_iff hV hKK).1 hc.1, hc.2⟩
    exact this.prod this
  · obtain ⟨v, t, hv, e⟩ := (hT.isFibreClass_iff hV hKK).1 hc.1
    obtain ⟨w, t', hw, e'⟩ := (hT.isFibreClass_iff hV hKK).1 hc.2.1
    obtain ⟨x, y, hx, hy, hxy⟩ := hc.2.2.2
    obtain ⟨a, b, hab, h1, h2⟩ := exists_adj_meets_of_commute hV hT hv hw
      (e ▸ e' ▸ hc.2.2.1) (hx.trans e) (hy.trans e') hxy
    exact ⟨a, b, hab, ⟨hc.1, e ▸ h1⟩, hc.2.1, e' ▸ h2⟩

omit hT hV hKK in
/-- **Finitely many bare tori and pairs of fibre classes** of a closed manifold. -/
theorem IsToral.finite_tori {X : ClosedOrientedManifold 3} (h : IsToral X) (x : X.carrier) :
    (orbit (FundamentalGroup X.carrier x) ''
        {P : Subgroup (FundamentalGroup X.carrier x) | IsBareTorus P}).Finite ∧
      (orbit (FundamentalGroup X.carrier x) ''
        fibrePairs (FundamentalGroup X.carrier x)).Finite := by
  obtain ⟨V, _, T, hT, hV, hKK⟩ := h.exists_isTorusTree x
  exact ⟨hT.finite_isBareTorus hV hKK, hT.finite_fibrePairs hV hKK⟩

end UniversalPairing
