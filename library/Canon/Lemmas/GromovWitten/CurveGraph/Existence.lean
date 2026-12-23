/-
Curves with nodes that are glued from given parts along a graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Pattern
import Canon.Lemmas.GromovWitten.FixedMaps.Existence

/-!
# Curves with given parts

Stable curves at the vertices of a graph are joined with one sphere for every edge to a connected
curve, which has the genus of the graph.

## Main results

* `GromovWitten.CurveGraph.exists_isJoined`
-/

open Function Set Topology Filter Canon.Models.RiemannSphereOnePoint StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (endPoint exists_markedSphere)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] {n : ℕ} {Γ : CurveGraph V E n}

/-- **Curves with given parts exist**: stable curves at the vertices of a connected graph and one
sphere for every edge are joined to a connected curve, which has the genus `g` of the graph.  The
components that come from the vertices are stable. -/
theorem exists_isJoined [Nonempty V] (hΓ : Γ.IsConnected)
    (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) {g : ℕ}
    (hg : (∑ v, Γ.genus v) + Fintype.card E + 1 = g + Fintype.card V)
    (C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)) :
    ∃ (D : NodalCurve n) (i : ∀ v, (C v).carrier → D.carrier)
      (j : E → OnePoint ℂ → D.carrier), Γ.IsJoined C D i j ∧ ConnectedSpace D.Glued ∧
      (∑ᶠ K : ConnectedComponents D.carrier,
        Surface.genus {x // ConnectedComponents.mk x = K}) + D.nodes + 1 =
          g + Nat.card (ConnectedComponents D.carrier) ∧
      ∀ v, ¬ Γ.IsPoint v → ∀ x, 2 < 2 * Surface.genus (connectedComponent (i v x)) +
        (D.specialSet ∩ connectedComponent (i v x)).ncard := by
  classical
  obtain ⟨B, β, hB, hβ⟩ := exists_markedSphere le_rfl
    (t := ![endPoint false, endPoint true, ((1 : ℂ) : OnePoint ℂ)]) fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp [endPoint] at hij ⊢
  let Cs : ∀ p : Γ.PartIndex, StableNodalCurve (Γ.partGenus p) (Γ.partPoints p) :=
    fun p => Sum.rec (motive := fun p => StableNodalCurve (Γ.partGenus p) (Γ.partPoints p))
      (fun v => C v) (fun _ => B) p
  obtain ⟨r, leg, hpat, hleg⟩ := exists_isGluingPattern hΓ hp hg
  obtain ⟨D, -, i, hi, hb, hn, hm⟩ := exists_isGluing hpat Cs
  set j : E → OnePoint ℂ → D.carrier := fun k => i (.inr k) ∘ β.toEquiv with hj
  -- the nodes
  have htip (s) : i (Γ.tip s).1 ((Cs (Γ.tip s).1).mark (Γ.tip s).2) = j s.1 (endPoint s.2) :=
    congrArg (i (.inr s.1)) ((hβ _).trans (by
      obtain ⟨k, s⟩ := s
      cases s <;> rfl))
  have hnode (z) : z ∈ D.nodePairs ↔
      (∃ v : {v // ¬ Γ.IsPoint v}, z ∈ Sym2.map (i (.inl v)) '' (C v).nodePairs) ∨
      (∃ (v : {v // ¬ Γ.IsPoint v}) (x : Fin (Γ.numPoints v)) (s : E × Bool),
        (Γ.slots v)[(x : ℕ)]? = some (Sum.inl s) ∧
          z = s(i (.inl v) ((C v).mark x), j s.1 (endPoint s.2))) ∨
      ∃ s t, s ≠ t ∧ Γ.slotVertex (.inl s) = Γ.slotVertex (.inl t) ∧
        Γ.IsPoint (Γ.slotVertex (.inl s)) ∧
        z = s(j s.1 (endPoint s.2), j t.1 (endPoint t.2)) := by
    rw [hn]
    constructor
    · rintro (hz | ⟨w, hw, rfl⟩)
      · obtain ⟨v | k, hz⟩ := mem_iUnion.1 hz
        · exact .inl ⟨v, hz⟩
        · obtain ⟨w, hw, -⟩ := hz
          exact absurd (hB ▸ hw : w ∈ (∅ : Set (Sym2 B.carrier))) (notMem_empty w)
      · rcases hw with ⟨v, x, s, hx, rfl⟩ | ⟨s, t, hst, hv, hs, rfl⟩
        · refine .inr (.inl ⟨v, x, s, hx, ?_⟩)
          rw [Sym2.map_mk, htip]
          rfl
        · refine .inr (.inr ⟨s, t, hst, hv, hs, ?_⟩)
          rw [Sym2.map_mk, htip, htip]
    · rintro (⟨v, hz⟩ | ⟨v, x, s, hx, rfl⟩ | ⟨s, t, hst, hv, hs, rfl⟩)
      · exact .inl (mem_iUnion.2 ⟨.inl v, hz⟩)
      · refine .inr ⟨_, .inl ⟨v, x, s, hx, rfl⟩, ?_⟩
        rw [Sym2.map_mk, htip]
        rfl
      · refine .inr ⟨_, .inr ⟨s, t, hst, hv, hs, rfl⟩, ?_⟩
        rw [Sym2.map_mk, htip, htip]
  -- the parts
  have hbj : Bijective (Sum.elim
      (fun p : Σ v : {v // ¬ Γ.IsPoint v}, (C v).carrier => i (.inl p.1) p.2)
      fun p : E × OnePoint ℂ => j p.1 p.2) := by
    refine (congrArg Bijective (funext ?_)).mp (hb.comp ((Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight fun _ => β.toEquiv))).trans
        (Equiv.sumSigmaDistrib fun p => (Cs p).carrier).symm).bijective)
    rintro (p | p) <;> rfl
  have := D.compactSpace
  let D' : NodalCurve n :=
    { carrier := D.carrier
      nodes := D.nodes
      node := D.node
      mark := fun y => D.mark (y.castAdd r)
      injective_branch := D.injective_branch
      injective_mark := D.injective_mark.comp (Fin.castAdd_injective _ _)
      mark_ne_branch := fun y => D.mark_ne_branch _ }
  obtain ⟨x₀⟩ : Nonempty D.carrier := nonempty_carrier D
  refine ⟨D', fun v => if hv : Γ.IsPoint v then fun _ => x₀ else i (.inl ⟨v, hv⟩), j,
    ⟨fun v hv => ?_, fun k => ?_, ?_, fun z => ?_, fun v x y hv hx => ?_, fun y s hy hs => ?_⟩,
    D.connected, D.genus_eq, fun v hv x => ?_⟩
  · simp only [dif_neg hv]
    exact ⟨(hi _).1, (hi _).2⟩
  · exact ⟨(hi _).1.comp β.mdifferentiable_toFun,
      (hi _).2.comp (biholHomeomorph β).isOpenEmbedding⟩
  · refine (congrArg Bijective (funext ?_)).mp hbj
    rintro (⟨⟨v, hv⟩, x⟩ | p)
    · simp only [Sum.elim_inl, dif_neg hv]
    · rfl
  · refine (hnode z).trans (or_congr ⟨?_, ?_⟩ (or_congr ⟨?_, ?_⟩ Iff.rfl))
    · rintro ⟨⟨v, hv⟩, hz⟩
      exact ⟨v, hv, by rwa [dif_neg hv]⟩
    · rintro ⟨v, hv, hz⟩
      exact ⟨⟨v, hv⟩, by rwa [dif_neg hv] at hz⟩
    · rintro ⟨⟨v, hv⟩, x, s, hx, hz⟩
      exact ⟨v, x, s, hv, hx, by rwa [dif_neg hv]⟩
    · rintro ⟨v, x, s, hv, hx, hz⟩
      exact ⟨⟨v, hv⟩, x, s, hx, by rwa [dif_neg hv] at hz⟩
  · rw [dif_neg hv]
    refine (hm _).trans ?_
    rw [(hleg y).1 ⟨v, hv⟩ x hx]
    rfl
  · refine (hm _).trans ?_
    rw [(hleg y).2 s hy hs, htip]
  · beta_reduce
    rw [dif_neg hv]
    refine (three_le_genus_add_ncard D _).trans (Nat.add_le_add_left (ncard_le_ncard
      (subset_inter ?_ inter_subset_right) ((((finite_range _).union
        (finite_range _))).inter_of_left _)) _)
    rintro y ⟨⟨l, rfl⟩ | hy, hyx⟩
    · rw [connectedComponent_apply (fun p => (hi p).2) hb (.inl ⟨v, hv⟩) x] at hyx
      obtain ⟨x', -, hx'⟩ := hyx
      obtain ⟨x, hlx, -⟩ := eq_markOf_of_apply_eq (Cs := Cs) hb.1 ((hm l).symm.trans hx'.symm)
      have hlt : (x : ℕ) < (Γ.slots v).length := x.2.trans_eq (numPoints_of_not_isPoint hv)
      rcases hs : (Γ.slots v)[(x : ℕ)] with s | y
      · exact absurd (hlx ▸ Sym2.mem_mk_left (seat ⟨v, hv⟩ x) (Γ.tip s)) (hpat.leg_notMem l _
          (.inl ⟨⟨v, hv⟩, x, s, List.getElem?_eq_some_iff.2 ⟨hlt, hs⟩, rfl⟩))
      · exact .inr ⟨y, congrArg D.mark (hpat.injective_leg
          (((hleg y).1 ⟨v, hv⟩ x (List.getElem?_eq_some_iff.2 ⟨hlt, hs⟩)).trans hlx.symm))⟩
    · exact .inl ((range_branch_eq D).ge hy)

end GromovWitten.CurveGraph
