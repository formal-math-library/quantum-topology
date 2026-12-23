/-
A connected null clasper gives the same surgery as one with one node.
-/
import Canon.Lemmas.Clasper.PairOfPants
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.EdgeRemoval
import Canon.Lemmas.FurtherNotions.NullClaspers.Replacement
import Canon.Lemmas.FurtherNotions.NullClaspers.Surgery

/-!
# Null claspers with one node

A node of a connected clasper with at least two nodes is removed: the surgery on its edges which do
not lead to other nodes gives the manifold back, and the other edges end in new leaves.  The clasper
stays null for a knot, so that the surgery on a connected null clasper is one on a connected null
clasper with one node.

## Main results

* `FurtherNotions.NullClaspers.exists_oneNodeFewer`
* `FurtherNotions.NullClaspers.exists_oneNode`
-/

open Set TopologicalSpace Clasper Function
open FurtherTheory.NullMove FurtherTheory.HomologyCylinders FurtherTheory.SurgeryBracket
open StatementNotions.NullType
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
  [PathConnectedSpace K.complement] {G : GraphClasper o K.carrier} {U : Set M}
  {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}

/-- **One node fewer.**  The surgery on a connected null clasper with at least two nodes is one on a
connected null clasper with one node fewer near it. -/
theorem exists_oneNodeFewer (hG : G.IsNullClasper K) (hc : IsConnected G.carrier)
    (hn : 2 ≤ G.numNodes) (hκ : G.IsSurgeryTube U κ) :
    ∃ (C : GraphClasper o K.carrier) (V : Set M) (θ : Fin C.numEdges × Bool → ℝ × ℂ → M),
      C.numNodes + 1 = G.numNodes ∧ G.numLeaves ≤ C.numLeaves + 1 ∧ IsConnected C.carrier ∧
        C.IsNullClasper K ∧ C.IsSurgeryTube V θ ∧ V ⊆ U ∧ IsReplacement o U κ θ := by
  classical
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let O : Opens M := ⟨U, hκ.isOpen⟩
  have hne : Nonempty O := hc.nonempty.elim fun w hw => ⟨⟨w, hκ.carrier_subset_tube hw⟩⟩
  have hKO := disjoint_of_isSurgeryTube hG.1.1 hκ
  have hκ' := hκ
  obtain ⟨ends, twist, χ, hχ, hU, hχκ⟩ := hκ
  have hcon := hχ.connected_incidenceGraph hc
  have : IsEmpty (Fin G.numDiskLeaves) := by
    rw [hG.1.1]
    infer_instance
  have h₀ := hχ.restrictOpens O fun c p hp => by
    show χ c p ∈ U
    exact hU.symm ▸ mem_iUnion.2 ⟨c, p, hp, rfl⟩
  rw [show (Subtype.val ⁻¹' K.carrier : Set O) = ∅ from
    eq_empty_of_forall_notMem fun x hx => disjoint_left.1 hKO x.2 hx] at h₀
  let κ₀ : Fin G.numEdges × Bool → ℝ × ℂ → O := fun x => opensLift O (κ x)
  have hκ₀ : ∀ x t w, ‖w‖ ≤ 1 → κ₀ (ends x) (t, w) =
      opensLift O (χ (endConstituent x)) (slotRot (endSlot x) (stdTube (t, w))) :=
    fun x t w hw => congrArg (Function.invFun (Subtype.val : O → M)) (hχκ x t w hw)
  have hval : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → (κ₀ x (t, w) : M) = κ x (t, w) := fun x t w hw =>
    coe_opensLift (U := O) (hκ'.apply_mem x t hw)
  obtain ⟨v, G', e, U', hc', hd', hn', hT, hav⟩ := exists_splitClasper h₀ hcon hn hκ₀
  let g : {e // ¬ IsKept ends v e} × Bool → Fin G.numEdges × Bool := fun z => (z.1, z.2)
  have hgi : Injective g := fun z z' h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  -- the surgery on the edges which are not kept
  obtain ⟨f, S, ν, hS, hfS, hf⟩ : ∃ (f : O → O) (S : Set O)
      (ν : {e // ¬ IsKept ends v e} × Bool → ℝ × ℂ → O), IsCompact S ∧ (∀ p ∉ S, f p = p) ∧
        IsFramedSurgery (o.restrictOpens O) (fun z => κ₀ (g z)) (o.restrictOpens O) f ν := by
    cases isEmpty_or_nonempty {e // ¬ IsKept ends v e}
    · exact ⟨id, ∅, fun z => κ₀ (g z), isCompact_empty, fun _ _ => rfl, isFramedSurgery_id _ _ _⟩
    · obtain ⟨ν, f, S, h⟩ := exists_exchange_notKept h₀ hcon hn (v := v) hκ₀
      exact ⟨f, S, ν, h.isCompact, h.apply_of_notMem, isFramedTubes_comp_injective
        (hκ'.restrictOpens (U := O) subset_rfl).isFramedTubes hgi fun _ => rfl, h.exchange⟩
  obtain ⟨C, eC, hC, hCc, hCd, hCn, hrep⟩ := exists_clasper_of_exchange (γ := K.carrier) hKO
    hf hS hfS hT fun z => hav (g z) z.1.2
  have hCcon : IsConnected C.carrier := by
    rw [hCc]
    refine hc'.image _ (continuous_subtype_val.comp_continuousOn
      (hf.2.1.continuousOn.mono fun p hp hm => ?_))
    obtain ⟨x, t, rfl⟩ := mem_iUnion.1 hm
    exact hav (g x) x.1.2 t 0 (by simp) (hT.carrier_subset_tube hp)
  have hCa : C.IsAllowable := (GraphClasper.isAllowable_iff_of_isConnected hCcon).2
    ⟨hCd.trans hd', by omega⟩
  refine ⟨C, _, _, by omega, ?_, hCcon, ?_, hC, ?_, ?_⟩
  · have hk : Fintype.card {e // ¬ IsKept ends v e} ≤ 2 := by
      obtain ⟨a, ha⟩ := exists_isKept_slot hcon hn v
      have hs : ∀ e : {e // ¬ IsKept ends v e}, ∃ s,
          (ends (.inr (.inr (v, s)))).1 = e := fun e => by
        obtain ⟨s, hs, -⟩ : ∃ s, (ends (.inr (.inr (v, s)))).1 = e ∧ _ := by
          simpa only [IsKept, not_forall, exists_prop] using e.2
        exact ⟨s, hs⟩
      choose s hs using hs
      refine (Fintype.card_le_of_injective (fun e => (⟨s e, fun h => e.2 ?_⟩ : {s // s ≠ a}))
        fun e e' h => Subtype.ext ?_).trans_eq (by simp)
      · rw [← hs e, h]
        exact ha
      · rw [← hs e, ← hs e', show s e = s e' from congrArg Subtype.val h]
    have h1 := G.two_mul_numEdges_eq
    have h2 := C.two_mul_numEdges_eq
    have h3 := Fintype.card_congr eC
    have h4 := Fintype.card_congr e
    have h5 := Fintype.card_subtype_compl (IsKept ends v)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h3 h4 h5
    have h6 := Fintype.card_subtype_le (IsKept ends v)
    rw [Fintype.card_fin] at h6
    have h7 := hG.1.1
    omega
  · refine isNullClasper_of_edges hc hG hκ' (Z := {e | ¬ IsKept ends v e}) (g := g)
      (fun y => ⟨by rintro ⟨z, rfl⟩; exact z.1.2, fun h => ⟨(⟨y.1, h⟩, y.2), rfl⟩⟩)
      ⟨isFramedTubes_comp_injective hκ'.isFramedTubes hgi fun _ => rfl,
        (IsTubeExchange.map hf.2 hf.1.isCompact_tubeCores.isClosed hS hfS contMDiff_subtype_val
          Subtype.val_injective (o.restrictOpens_preserves O)).congr_tube fun z t w hw =>
            (hval _ t w hw.le).symm⟩ (fun t => Eq.symm <| extend_apply' _ _ _ fun ⟨p, hp⟩ =>
      disjoint_left.1 hKO p.2 (mem_iUnion.2 ⟨0, t, hp.symm⟩)) hCa (by omega) hC
      (e := fun x => ((e.symm (eC x).1).1, (eC x).2)) fun x t w hw => ?_
    rw [← hval _ t w hw]
    exact (Subtype.val_injective.extend_apply (Subtype.val ∘ f) id _).symm
  · rintro _ ⟨p, -, rfl⟩
    exact (f p).2
  · refine hrep.of_equiv ((Equiv.sumProdDistrib _ _ _).symm.trans
      (((Equiv.sumComm _ _).trans ((e.symm.sumCongr (Equiv.refl _)).trans
        (Equiv.sumCompl (IsKept ends v)))).prodCongr (Equiv.refl Bool))) ?_
    rintro (x | x) t w hw
    exacts [hval _ t w hw, hval _ t w hw]

/-- **Reduction to one node.**  The surgery on a connected null clasper is one on a connected null
clasper with one node near it. -/
theorem exists_oneNode (hG : G.IsNullClasper K) (hc : IsConnected G.carrier)
    (hκ : G.IsSurgeryTube U κ) :
    ∃ (C : GraphClasper o K.carrier) (V : Set M) (θ : Fin C.numEdges × Bool → ℝ × ℂ → M),
      C.numNodes = 1 ∧ G.numLeaves + 1 ≤ C.numLeaves + G.numNodes ∧ IsConnected C.carrier ∧
        C.IsNullClasper K ∧ C.IsSurgeryTube V θ ∧ V ⊆ U ∧ IsReplacement o U κ θ := by
  induction h : G.numNodes using Nat.strong_induction_on generalizing G U with
  | _ n ih =>
    obtain h1 | h2 := Nat.lt_or_ge G.numNodes 2
    · have := hG.2.1
      exact ⟨G, U, κ, by omega, by omega, hc, hG, hκ, subset_rfl, .refl⟩
    · obtain ⟨C, V, θ, hn, hl, hCc, hC, hθ, hV, hr⟩ := exists_oneNodeFewer hG hc h2 hκ
      obtain ⟨C', V', θ', hn', hl', hCc', hC', hθ', hV', hr'⟩ :=
        ih C.numNodes (by omega) hC hCc hθ rfl
      exact ⟨C', V', θ', hn', by omega, hCc', hC', hθ', hV'.trans hV, hr.trans hr' hV⟩

end FurtherNotions.NullClaspers

end
