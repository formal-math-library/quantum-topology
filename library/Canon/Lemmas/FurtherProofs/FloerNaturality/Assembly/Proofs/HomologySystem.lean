/-
The canonical system of Floer groups from the naturality maps of Floer complexes.
-/
import Canon.Lemmas.FurtherTheory.Naturality.DiagramImage
import Canon.Lemmas.FloerTheory.TriangleEdges.Reduction
import Canon.Lemmas.Supplements.StripFamilies
import Canon.Lemmas.Supplements.StructureJoinings.Proofs.FamilyMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.InducedMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.Proofs.SurfaceLinks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.StabilisationInverse
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepMaps
import Canon.StatementNotions.ChainNaturality

/-!
# From Floer complexes to Floer groups

Suppose any two vertices have a naturality map of their Floer complexes and any two such maps are
homotopic.  Then all of them are homotopy equivalences, the map of Floer groups of each move is
induced by one of them, and the induced isomorphisms form the canonical system.

## Main results

* `FurtherProofs.FloerNaturality.exists_isNaturalityMap_of_isStepMap`: the maps of moves are
  induced ones.
* `FurtherProofs.FloerNaturality.exists_isJoinedSystem`: the canonical system.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer FloerAnalysis StatementNotions
open Supplements.StructureJoinings (isSurfaceMap_of_isStripFamily)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n k : FloerVertex X f s}

/-- A map that induces one of Floer groups is an equivariant chain map. -/
private theorem areHomotopic_self {φ : n.Chains →ₗ[ZMod 2] k.Chains}
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] k.floerGroup} (h : InducesOnHomology φ m) :
    n.AreHomotopic k φ φ :=
  IsEquivariantChainMap.homotopic ⟨h.2.1, h.1⟩

section Steps

variable (hE : ∀ n k : FloerVertex X f s, ∃ φ, IsNaturalityMap n k φ)
  (hU : ∀ (n k : FloerVertex X f s) φ ψ, IsNaturalityMap n k φ → IsNaturalityMap n k ψ →
    n.AreHomotopic k φ ψ)
include hE hU

/-- Naturality maps have homotopy inverses. -/
private theorem exists_isHomotopyInverse {φ : n.Chains →ₗ[ZMod 2] k.Chains}
    (hφ : IsNaturalityMap n k φ) : ∃ ψ, n.IsHomotopyInverse k φ ψ := by
  obtain ⟨ψ, hψ⟩ := hE k n
  exact ⟨ψ, (hU _ _ _ _ hφ hφ).1, (hU _ _ _ _ hψ hψ).1, hU _ _ _ _ (hφ.trans hψ) (.refl n),
    hU _ _ _ _ (hψ.trans hφ) (.refl k)⟩

/-- All naturality maps between two vertices induce one isomorphism of Floer groups. -/
private theorem exists_equiv_inducesOnHomology (n k : FloerVertex X f s) :
    ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup,
      ∀ φ, IsNaturalityMap n k φ → InducesOnHomology φ e.toLinearMap := by
  obtain ⟨φ, hφ⟩ := hE n k
  obtain ⟨ψ, h, h', h₁, h₂⟩ := exists_isHomotopyInverse hE hU hφ
  obtain ⟨m, hm⟩ := exists_inducesOnHomology h.2 h.1
  obtain ⟨m', hm'⟩ := exists_inducesOnHomology h'.2 h'.1
  refine ⟨.ofLinearMap m m' ?_ ?_, fun φ' hφ' =>
    inducesOnHomology_of_areHomotopic hm (hU _ _ _ _ hφ hφ')⟩
  · exact (inducesOnHomology_of_areHomotopic (hm.comp hm') h₂).unique .id
  · exact (inducesOnHomology_of_areHomotopic (hm'.comp hm) h₁).unique .id

/-- **The map of a move is induced by a naturality map.** -/
theorem exists_isNaturalityMap_of_isStepMap {m : n.floerGroup →ₗ[(ZMod 2)[X]] k.floerGroup}
    (hm : IsStepMap n k m) : ∃ φ, IsNaturalityMap n k φ ∧ InducesOnHomology φ m := by
  induction hm with
  | diffeomorphism d hd m hm =>
    obtain ⟨-, h, hh, hi⟩ := hm
    exact ⟨_, .diffeomorphism d hd h hh _ (areHomotopic_self hi), hi⟩
  | continuation m hm =>
    obtain ⟨T, K, hK, hreg, hi⟩ := hm
    exact ⟨_, (isSurfaceMap_of_isStripFamily hK hreg (areHomotopic_self hi)).isNaturalityMap, hi⟩
  | perturbation hs h hh m hm => exact ⟨_, .perturbation hs h hh _ (areHomotopic_self hm), hm⟩
  | upper σ m hm =>
    obtain ⟨φ, hφ, ψ, hψ⟩ := exists_isUpperChainMap σ
    obtain ⟨m', hm'⟩ := exists_inducesOnHomology hψ.1.2 hψ.1.1
    obtain rfl := FloerTheory.TriangleEdges.isMap_unique_upper σ hm (isMap_of_isUpperChainMap hφ hm')
    exact ⟨φ, .upper σ φ hφ, hm'⟩
  | lower σ m hm =>
    obtain ⟨φ, hφ, ψ, hψ⟩ := exists_isLowerChainMap σ
    obtain ⟨m', hm'⟩ := exists_inducesOnHomology hψ.1.2 hψ.1.1
    obtain rfl := FloerTheory.TriangleEdges.isMap_unique_lower σ hm (isMap_of_isLowerChainMap hφ hm')
    exact ⟨φ, .lower σ φ hφ, hm'⟩
  | stabilisation K hs hK ε J' stretched long m hm =>
    obtain ⟨σ, c, ⟨-, hε, h, hp, hσ⟩, ⟨T, L, hL, hreg, hc⟩, rfl⟩ := hm
    have hi := hc.comp hσ
    exact ⟨_, .stabilisation K hs hK ε J' stretched long _
      ⟨hε, h, _, σ, hp, rfl, hσ, T, L, hL, hreg, areHomotopic_self hi⟩, hi⟩
  | symm m _ ih =>
    obtain ⟨φ, hφ, hi⟩ := ih
    obtain ⟨ψ, hψ⟩ := exists_isHomotopyInverse hE hU hφ
    obtain ⟨m', hm'⟩ := exists_inducesOnHomology hψ.2.1.2 hψ.2.1.1
    have e : m' ∘ₗ m.toLinearMap = LinearMap.id :=
      (inducesOnHomology_of_areHomotopic (hm'.comp hi) hψ.2.2.1).unique .id
    obtain rfl : m' = m.symm.toLinearMap := (LinearEquiv.eq_comp_toLinearMap_symm _ _).2 e
    exact ⟨ψ, .symm hφ ψ hψ, hm'⟩

end Steps

section Chains

variable {Φ : ∀ n k : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup}
  (hΦ : ∀ n k φ, IsNaturalityMap n k φ → InducesOnHomology φ (Φ n k).toLinearMap)
include hΦ

/-- A naturality map is a composite of the maps of moves. -/
private theorem reflTransGen_isStepMap
    (hsymm : ∀ n k, (Φ n k).symm = Φ k n) {φ : n.Chains →ₗ[ZMod 2] k.Chains}
    (hφ : IsNaturalityMap n k φ) :
    Relation.ReflTransGen (fun a b => IsStepMap a b (Φ a b).toLinearMap) n k := by
  have : Std.Symm fun a b : FloerVertex X f s => IsStepMap a b (Φ a b).toLinearMap :=
    ⟨fun a b h => hsymm a b ▸ .symm _ h⟩
  induction hφ with
  | refl n => exact .refl
  | lower σ φ hφ =>
    exact .single (.lower σ _ (isMap_of_isLowerChainMap hφ (hΦ _ _ _ (.lower σ φ hφ))))
  | upper σ φ hφ =>
    exact .single (.upper σ _ (isMap_of_isUpperChainMap hφ (hΦ _ _ _ (.upper σ φ hφ))))
  | stabilisation K hs hK ε J' stretched long φ hφ =>
    obtain ⟨hε, h, _, σ, hp, rfl, hσ, T, L, hL, hreg, hhom⟩ := id hφ
    obtain ⟨c, hc, -⟩ := exists_bijective_continuationChainMap long hL hreg
    exact .single (.stabilisation K hs hK ε J' stretched long _ ⟨σ, c,
      ⟨stretched.1, hε, h, hp, hσ⟩, ⟨T, L, hL, hreg, hc⟩, (inducesOnHomology_of_areHomotopic
        (hΦ _ _ _ (.stabilisation K hs hK ε J' stretched long φ hφ)) hhom).unique (hc.comp hσ)⟩)
  | diffeomorphism d hd h hh φ hφ =>
    exact .single (.diffeomorphism d hd _ ⟨FurtherTheory.Naturality.pushesForward_self hd s, h, hh,
      inducesOnHomology_of_areHomotopic (hΦ _ _ _ (.diffeomorphism d hd h hh φ hφ)) hφ⟩)
  | @continuation n J hJ φ hφ =>
    obtain ⟨U, hU, T, K, hK, hreg, h⟩ := id hφ
    have hi := inducesOnHomology_of_areHomotopic
      (hΦ n { n with path := J, mem_generic := hJ } φ (.continuation φ hφ)) h
    exact .single (.continuation (n := n) (J := J) (hJ := hJ) _
      ⟨T, K, Supplements.isStripFamily_univ hK, hreg, hi⟩)
  | perturbation hs h hh φ hφ =>
    exact .single (.perturbation hs h hh _
      (inducesOnHomology_of_areHomotopic (hΦ _ _ _ (.perturbation hs h hh φ hφ)) hφ))
  | symm _ ψ hψ ih => exact symm ih
  | trans _ _ ih ih' => exact ih.trans ih'

end Chains

/-- **The canonical system of Floer groups** from the naturality maps of Floer complexes. -/
theorem exists_isJoinedSystem [Nonempty (FloerVertex X f s)]
    (hE : ∀ n k : FloerVertex X f s, ∃ φ, IsNaturalityMap n k φ)
    (hU : ∀ (n k : FloerVertex X f s) φ ψ, IsNaturalityMap n k φ → IsNaturalityMap n k ψ →
      n.AreHomotopic k φ ψ) :
    ∃ Φ : ∀ n k : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup,
      IsJoinedSystem Φ := by
  choose Φ hΦ using exists_equiv_inducesOnHomology hE hU
  have hrefl : ∀ n, Φ n n = LinearEquiv.refl _ _ := fun n =>
    LinearEquiv.toLinearMap_injective ((hΦ n n _ (.refl n)).unique .id)
  have htrans : ∀ n k l, (Φ n k).trans (Φ k l) = Φ n l := fun n k l => by
    obtain ⟨φ, hφ⟩ := hE n k
    obtain ⟨ψ, hψ⟩ := hE k l
    exact LinearEquiv.toLinearMap_injective
      (((hΦ k l ψ hψ).comp (hΦ n k φ hφ)).unique (hΦ n l _ (hφ.trans hψ)))
  refine ⟨Φ, inferInstance, ⟨hrefl, htrans⟩, fun n k m hm => ?_, fun n k => ?_⟩
  · obtain ⟨φ, hφ, hi⟩ := exists_isNaturalityMap_of_isStepMap hE hU hm
    exact hi.unique (hΦ n k φ hφ)
  · obtain ⟨φ, hφ⟩ := hE n k
    refine reflTransGen_isStepMap hΦ (fun n k => LinearEquiv.ext fun x => ?_) hφ
    rw [LinearEquiv.symm_apply_eq]
    exact (LinearEquiv.congr_fun ((htrans k n k).trans (hrefl k)) x).symm

end FurtherProofs.FloerNaturality

end
