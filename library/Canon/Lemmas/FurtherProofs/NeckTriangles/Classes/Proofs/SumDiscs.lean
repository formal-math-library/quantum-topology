/-
Classes of discs of a stabilised triple from its parts.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ModelDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelGenerators
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.DiscClasses

/-!
# Sums of classes of discs

A class of discs of a triple and one of the torus make a class of the model of the stabilised
triple.  Its domain is on the old surface that of the first class, up to a constant.

## Main results

* `FurtherProofs.NeckTriangles.mk_curve_snoc`: the glued tuple of points of circles.
* `FurtherProofs.NeckTriangles.exists_sumDisc`: the class.
-/

open Set Metric Filter Topology Manifold3 FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Surgery
  FloerTheory.AbsoluteGrading HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))

/-- The points of the circles of a family of the stabilised triple at given angles. -/
theorem mk_curve_snoc {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ) (i : Fin 3)
    {s : Fin D.d → ℝ} {s₀ : ℝ} {x : SymmetricProductSpace D.Surface D.d} {e : AngleTorus}
    (hx : mk (fun k => D.curve i k (Circle.exp (s k))) = x) (he : δ i (Circle.exp s₀) = e) :
    mk (fun k => (modelMultiDiagram D c hc hdis hδ).curve i k
      (Circle.exp ((Fin.snoc s s₀ : Fin (D.d + 1) → ℝ) k))) =
      gluePoint (oldMap c) (x, newMap c e) := by
  subst hx he
  rw [gluePoint_mk]
  refine ((mk_eq_mk_iff _ _).2 ⟨finRotate _, Eq.trans (funext fun k => ?_)
    (Fin.snoc_eq_cons_rotate (v := oldMap c ∘ fun k => D.curve i k (Circle.exp (s k)))
      (a := newMap c (δ i (Circle.exp s₀))))⟩).symm
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [(curve_modelMultiDiagram hc hdis hδ i).2, Fin.snoc_last, Fin.snoc_last]
    rfl
  · rw [(curve_modelMultiDiagram hc hdis hδ i).1, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

/-- **Classes of discs add up.** -/
theorem exists_sumDisc (hk : D.k = 1) {T : MarkedCircles} {i j : Fin 3} (hij : i ≠ j)
    {x y : D.Generator i j} {e e' : AngleTorus}
    {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    (hx' : x'.1 = gluePoint (oldMap c) (x.1, newMap c e))
    (hy' : y'.1 = gluePoint (oldMap c) (y.1, newMap c e'))
    (φ : D.DiscClass x y) {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ f)
    (φ₂ : T.diagram.DiscClass ⟨mk fun _ => e, T.mem_torus hx'⟩ ⟨mk fun _ => e', T.mem_torus hy'⟩) :
    ∃ (φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y')
      (g : ModelSurface c → ℤ) (κ : ℤ),
      IsDomain (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' g ∧
      ∀ p ∈ (oldMap c).source, g (oldMap c p) = f p + κ := by
  have hδ := T.isTorusSystem
  let M := modelMultiDiagram D c hc hdis hδ
  obtain ⟨f₂, hf₂⟩ := exists_isDomain φ₂
  have hd := disjoint_circleSet hdis hδ
  have hfc : ∀ p ∈ (c.coord 0).source, f p = f (c.point 0) := fun p hp =>
    domain_eq_of_mem_coord_source hc (hdis.mono_right subset_union_left) hf hp
  set h : AngleTorus → ℤ := fun y => f₂ y - f₂ (torusCoordinates.point 0)
  have hh : ∀ y ∈ (torusCoordinates.coord 0).source, h y = 0 := fun y hy => sub_eq_zero.2
    (domain_eq_of_mem_coord_source (D := T.diagram) torusCoordinates_target
      (disjoint_right.2 fun p hp hp' => by
        obtain ⟨a, ha⟩ := mem_iUnion.1 hp
        obtain ⟨k, t, rfl⟩ := mem_iUnion.1 ha
        exact hδ.notMem a t hp') hf₂ hy)
  have hfi := fun p (hp : p ∉ circleSet (D.curve i) ∪ circleSet (D.curve j)) =>
    hf.eventually_eq (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) hp
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjb⟩ := exists_boundary_jumps
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) hf
  obtain ⟨s₂, t₂, s₂', t₂', hs₂, ht₂, hs₂', ht₂', hja₂, hjb₂⟩ := exists_boundary_jumps
    (T.diagram.isCurveFamily_curve i) (T.diagram.isCurveFamily_curve j) hf₂
  have hpt : ∀ {a : Fin 3} {r : Fin 1 → ℝ} {q : AngleTorus},
      mk (fun k => T.diagram.curve a k (Circle.exp (r k))) = mk (fun _ : Fin 1 => q) →
      T.circle a (Circle.exp (r 0)) = q := fun he => by
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 he
    simpa [Subsingleton.elim (σ 0) 0] using (congrFun hσ 0).symm
  let g : ModelSurface c → ℤ := handleDomain (D := D.pair 0 1 (by decide)) c f h
  have key : ∀ {a b : Fin 3} {s t : Fin D.d → ℝ} {s₂ t₂ : Fin 1 → ℝ}
      {x y : SymmetricProductSpace D.Surface D.d} {e e' : AngleTorus},
      mk (fun k => D.curve a k (Circle.exp (s k))) = x →
      mk (fun k => D.curve a k (Circle.exp (t k))) = y →
      mk (fun k => T.diagram.curve a k (Circle.exp (s₂ k))) = mk (fun _ : Fin 1 => e) →
      mk (fun k => T.diagram.curve a k (Circle.exp (t₂ k))) = mk (fun _ : Fin 1 => e') →
      (∀ k θ, (∀ l, D.curve a k (Circle.exp θ) ∉ range (D.curve b l)) →
        HasJump f (D.curve a k) θ (crossCount θ (s k) (t k))) →
      (∀ k θ, (∀ l, T.diagram.curve a k (Circle.exp θ) ∉ range (T.diagram.curve b l)) →
        HasJump f₂ (T.diagram.curve a k) θ (crossCount θ (s₂ k) (t₂ k))) →
      HasEdgeEnds (S := ModelSurface c) (d := D.d + 1) g (M.curve a) (circleSet (M.curve b))
        (gluePoint (oldMap c) (x, newMap c e)) (gluePoint (oldMap c) (y, newMap c e'))
        (Fin.snoc s (s₂ 0)) (Fin.snoc t (t₂ 0)) := by
    intro a b s t s₂ t₂ x y e e' hs ht hs₂ ht₂ hj hj₂
    refine ⟨mk_curve_snoc hc hdis hδ a hs (hpt hs₂), mk_curve_snoc hc hdis hδ a ht (hpt ht₂),
      fun k θ hk => ?_⟩
    refine hasEdgeEnds_handleDomain (D := D.pair 0 1 (by decide)) hc hfc hh (a := D.curve a)
      (b := D.curve b) (c := D.curve b) ((curve_notMem_coord_source hdis).1 a) (δa := T.circle a)
      (δb := T.circle b) (δc := T.circle b) (hδ.notMem a)
      (fun k θ hθ => hj k θ fun l hl => hθ (Or.inl (mem_iUnion.2 ⟨l, hl⟩))) (fun θ hθ => ?_) k θ
      fun hm => hk (or_self_iff.1 hm)
    have := (hj₂ 0 θ fun l hl => hθ (Or.inl hl)).add
      (hasJump_const (-f₂ (torusCoordinates.point 0)))
    rwa [add_zero] at this
  have hk' : M.d = M.genus := by
    have := M.d_add_one
    have : M.k = 1 := hk
    omega
  have hg : ∀ p ∉ circleSet (M.curve i) ∪ circleSet (M.curve j), ∀ᶠ q in 𝓝 p, g q = g p := by
    refine fun p hp => eventually_handleDomain_eq (D := D.pair 0 1 (by decide)) hfc hh hfi
      (B := (circleSet fun _ : Fin 1 => T.circle i) ∪ circleSet fun _ : Fin 1 => T.circle j)
      (fun y hy => ?_) fun hm => hp ?_
    · filter_upwards [hf₂.eventually_eq (T.diagram.isCurveFamily_curve i)
        (T.diagram.isCurveFamily_curve j) hy] with z hz
      exact congrArg (· - f₂ (torusCoordinates.point 0)) hz
    · have h₁ := circleSet_modelMultiDiagram hc hdis hδ i
      have h₂ := circleSet_modelMultiDiagram hc hdis hδ j
      rw [image_union, image_union] at hm
      rcases hm with (hm | hm) | (hm | hm)
      exacts [Or.inl (h₁.superset (Or.inl hm)), Or.inr (h₂.superset (Or.inl hm)),
        Or.inl (h₁.superset (Or.inr hm)), Or.inr (h₂.superset (Or.inr hm))]
  obtain ⟨φ', κ, hφ'⟩ := exists_isDomain_add (hk' ▸ M.isOfType) M.d_pos (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.transverse i j hij) (x := x'.1) (y := y'.1) hg
    (hx' ▸ hy' ▸ key hs ht hs₂ ht₂ hja hja₂) (hx' ▸ hy' ▸ key hs' ht' hs₂' ht₂' hjb hjb₂)
  exact ⟨φ', fun p => g p + κ, κ, hφ', fun p hp => congrArg (· + κ)
    (handleDomain_oldMap (D := D.pair 0 1 (by decide)) hfc hh hp)⟩

end FurtherProofs.NeckTriangles

end
