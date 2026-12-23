/-
Chains of blow-downs between states of integer polygons.
-/
import Canon.Lemmas.Kirby.DualHandles.StateChain
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.BoundaryMoves.BlownDownKnot
import Canon.Lemmas.Knot.PolygonChain.NumberedDrawing

/-!
# Framed states related by Fenn–Rourke moves

Two framed states of integer polygons are related when every framed link around the first is
Fenn–Rourke equivalent to every one around the second.  Blow-downs in normal positions relate
states, so does one code at the ends of two checked runs, and the relation is an equivalence.

## Main definitions

* `Kirby.ExoticTrace.MovesRelated`: related framed states.

## Main results

* `Kirby.ExoticTrace.MovesRelated.of_isBlowDownPosition`,
  `Kirby.ExoticTrace.MovesRelated.of_runs_draws`: the two kinds of steps.
* `Kirby.ExoticTrace.MovesRelated.symm`, `Kirby.ExoticTrace.MovesRelated.trans`: chains.
-/

open Kirby.DualHandles Knot Knot.PolygonChain Metric PolyLink
open scoped Manifold

noncomputable section

namespace Kirby.ExoticTrace

/-- The states are embedded and the framed links around the one are Fenn–Rourke equivalent to
those around the other. -/
structure MovesRelated {m n : ℕ} (S : List (List IntPoint)) (f : Fin m → ℤ)
    (T : List (List IntPoint)) (g : Fin n → ℤ) : Prop where
  /-- The first state is embedded. -/
  embedded_left : (realLink (stateLists m S)).Embedded
  /-- The second state is embedded. -/
  embedded_right : (realLink (stateLists n T)).Embedded
  /-- The framed links are related. -/
  related : ∀ (L : Knot.Link 𝓘(ℝ, R3) R3 m) (L' : Knot.Link 𝓘(ℝ, R3) R3 n),
    IsRoundedBy (realLink (stateLists m S)) L → IsRoundedBy (realLink (stateLists n T)) L' →
      FennRourkeEquivalent (⟨L.toSphere, f⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        ⟨L'.toSphere, g⟩

namespace MovesRelated

variable {l m n : ℕ} {S T U : List (List IntPoint)} {e : Fin l → ℤ} {f : Fin m → ℤ}
  {g : Fin n → ℤ}

/-- The relation is symmetric. -/
theorem symm (h : MovesRelated S f T g) : MovesRelated T g S f :=
  ⟨h.embedded_right, h.embedded_left, fun L L' hL hL' => fennRourkeEquivalent_iff_eqvGen.2
    (Relation.EqvGen.symm _ _ (fennRourkeEquivalent_iff_eqvGen.1 (h.related L' L hL' hL)))⟩

/-- The relation is transitive. -/
theorem trans (h : MovesRelated S e T f) (h' : MovesRelated T f U g) : MovesRelated S e U g :=
  ⟨h.embedded_left, h'.embedded_right, fun L L' hL hL' =>
    let ⟨M, hM⟩ := exists_isRoundedBy h.embedded_right
    (h.related L M hL hM).trans (h'.related M L' hM hL')⟩

/-- The lists of a state after its first component. -/
theorem stateLists_tail (S : List (List IntPoint)) (i : Fin n) :
    stateLists n S.tail i = stateLists (n + 1) S i.succ := by
  cases S <;> simp [stateLists]

/-- **A blow-down.**  If the squares of the linking numbers with the circle are `d`, the circle
framed one disappears, the framings drop by `d` and the strands are turned. -/
theorem of_isBlowDownPosition {strands : List (Strand n)} {f : Fin (n + 1) → ℤ} {d : Fin n → ℤ}
    (h : IsBlowDownPosition (stateLists (n + 1) S) (stateLists (n + 1) T) strands)
    (hS : (realLink (stateLists (n + 1) S)).Embedded)
    (hT : (realLink (stateLists (n + 1) T)).Embedded) (hf : f 0 = 1)
    (hd : ∀ L, IsRoundedBy (realLink (stateLists (n + 1) S)) L →
      ∀ i, L.linkingNumber i.succ 0 ^ 2 = d i) (hg : ∀ i, g i = f i.succ - d i) :
    MovesRelated S f T.tail g := by
  have hfun : (fun i => realLink (stateLists (n + 1) T) (Fin.succEmb n i)) =
      realLink (stateLists n T.tail) :=
    funext fun i => by rw [realLink, realLink, stateLists_tail]; rfl
  have hE : (realLink (stateLists n T.tail)).Embedded := hfun ▸
    ⟨fun k => hT.three_le _, fun k => hT.nodup _,
      fun k k' hk => hT.disjoint _ _ ((Fin.succEmb n).injective.ne hk),
      fun a ⟨k, ha⟩ b ⟨k', hb⟩ => hT.inter a ⟨_, ha⟩ b ⟨_, hb⟩⟩
  refine ⟨hS, hE, fun L L' hL hL' => ?_⟩
  obtain ⟨M, hM⟩ := exists_isRoundedBy hT
  have hM' := hM.sublink hT (Fin.succEmb n)
  rw [hfun] at hM'
  exact (h.fennRourkeEquivalent hS hT hL hM hf fun i => by rw [hg, hd L hL]).trans
    (Relation.ReflTransGen.single (Or.inl (show Knot.IntFramedLink.IsotopicB _ _ from
      ⟨Equiv.refl _, fun _ => false,
        (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => by simp)).trans
          (hM'.isotopic hL' hE).toSphere,
        fun _ => rfl⟩)))

/-- **One code at the ends of two runs** relates two framed states, the framings matched through
the passages of the code. -/
theorem of_runs_draws {k : ℕ} {D : Diagram.PD} {a a' : Fin k → ℕ} {c c' : ℕ}
    {u : (j : Fin k) → Fin (a j + 1) → Point} {u' : (j : Fin k) → Fin (a' j + 1) → Point}
    {A B : Fin D.numCrossings → Σ j : Fin k, Fin (a j + 1)}
    {A' B' : Fin D.numCrossings → Σ j : Fin k, Fin (a' j + 1)}
    {ε ε' : Fin D.numCrossings → ℤˣ} {steps steps' : List Step}
    {S' T T' : List (List IntPoint)} {f f' : Fin k → ℤ}
    (hD : Diagram.IntPolygons.Draws D u A B ε) (hD' : Diagram.IntPolygons.Draws D u' A' B' ε')
    (e : Equiv.Perm (Fin k)) (δ : Fin k → Bool)
    (he : ∀ d, e (Diagram.IntPolygons.passage A B d).1 =
      (Diagram.IntPolygons.passage A' B' d).1)
    (hδ : ∀ d, decide (Diagram.IntPolygons.direction u A B ε d = 1) =
      (decide (Diagram.IntPolygons.direction u' A' B' ε' d = 1) !=
        δ (Diagram.IntPolygons.passage A' B' d).1))
    (hc : 0 < c) (hlen : S.length = k) (hS : (realLink (stateLists k S)).Embedded)
    (hrun : run steps (scaleState c S) = some T)
    (hu : ∀ i : Fin k, (T.getD i []).IsRotated (List.ofFn (u i)))
    (hc' : 0 < c') (hlen' : S'.length = k) (hS' : (realLink (stateLists k S')).Embedded)
    (hrun' : run steps' (scaleState c' S') = some T')
    (hu' : ∀ i : Fin k, (T'.getD i []).IsRotated (List.ofFn (u' i)))
    (hf : ∀ j, f j = f' (e j)) : MovesRelated S f S' f' :=
  symm ⟨hS', hS, fun _ _ hL' hL => Relation.ReflTransGen.single (Or.inl
    (framed_isotopicB_of_runs_draws hD hD' e δ he hδ hc hlen hS hrun hu hc' hlen' hS' hrun' hu'
      hL hL' hf))⟩

/-- **Blow-downs to two knots.**  If two related states both have framings `(1, 0)` with linking
number `±1` and their circles blow down to `K` and `K'` up to direction, then `K` and `K'` framed
`-1` are Fenn–Rourke equivalent. -/
theorem fennRourkeEquivalent_knots {S' : List (List IntPoint)}
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : MovesRelated S ![1, 0] S' ![1, 0])
    (hK : ∀ L, IsRoundedBy (realLink (stateLists 2 S)) L → FennRourkeEquivalent
      (⟨L.toSphere, ![1, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) ⟨K, fun _ => -1⟩)
    (hK' : ∀ L, IsRoundedBy (realLink (stateLists 2 S')) L → FennRourkeEquivalent
      (⟨L.toSphere, ![1, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) ⟨K', fun _ => -1⟩) :
    FennRourkeEquivalent (⟨K, fun _ => -1⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      ⟨K', fun _ => -1⟩ := by
  obtain ⟨L, hL⟩ := exists_isRoundedBy h.embedded_left
  obtain ⟨L', hL'⟩ := exists_isRoundedBy h.embedded_right
  exact (fennRourkeEquivalent_iff_eqvGen.2 (Relation.EqvGen.symm _ _
    (fennRourkeEquivalent_iff_eqvGen.1 (hK L hL)))).trans
      ((h.related L L' hL hL').trans (hK' L' hL'))

end MovesRelated

end Kirby.ExoticTrace

end
