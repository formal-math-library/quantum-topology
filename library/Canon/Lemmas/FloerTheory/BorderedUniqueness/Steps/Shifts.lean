/-
Small shifts of one family in bands: their generators correspond and no triangles form a cycle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangular.Collapse
import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators
import Canon.Lemmas.FloerAnalysis.HS.TranslateWindows

/-!
# Shifts of one family

The circles `b` are the cores of disjoint bands and each family `c k` consists of low graphs in
them.  The crossings of `a` with such a family correspond to those with the cores, so the
generators of `(a, b)` have copies in every `(a, c k)`, nearby and on the same circles.  Seen from
the far points of `(a, b)` a non-negative domain of `(a, c k, c l)` between copies of different
generators is a non-negative domain of the admissible diagram `(a, b)` between these, so such
domains form no cycle, whichever shifts they join and in whichever order.

## Main results

* `FloerTheory.BorderedUniqueness.not_transGen_self_of_shifts`: no cycle.
* `FloerTheory.BorderedUniqueness.exists_shiftEquivs`: the copies, for all low graphs.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {Q K w : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ι : Type*}
  {c : ι → Fin d → Circle → S}

/-- **No cycle among shifts.**  Copies that sit in the windows of the far data of `(a, b)` as
positions that tell them apart are not joined in a cycle by the non-negative triangle domains of
any two of the families off the far data. -/
theorem not_transGen_self_of_shifts (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : ∀ k, IsCurveFamily (c k)) (hfar : IsFarData a b Q K circ lo hi ch q) (hwQ : w ⊆ Q)
    (hcK : ∀ k, Disjoint (circleSet (c k)) K) (hadm : IsAdmissibleDiagram univ a b w) {P : Type*}
    {pt : ι → P → SymmetricProductSpace S d} {pos : P → Fin d → ℝ} {par : ι → P → Fin d → ℝ}
    (hpar : ∀ k i, SymmetricProductSpace.mk (fun m => a m (Circle.exp (par k i m))) = pt k i)
    (hwin : ∀ k i, ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (par k i (circ p)) = windowCount (lo p) (hi p) (pos i (circ p)))
    (hinj : ∀ i j, (∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (pos i (circ p)) = windowCount (lo p) (hi p) (pos j (circ p))) →
        i = j)
    {r : P → P → Prop}
    (hr : ∀ i j, r i j → i ≠ j ∧ ∃ k l z f, IsTriangleDomain a (c k) (c l) (pt k i) z (pt l j) f ∧
      (∀ u ∈ w, f u = 0) ∧
      ∀ u ∈ (univ \ (circleSet a ∪ circleSet (c k))) \ circleSet (c l), 0 ≤ f u)
    (i : P) : ¬ Relation.TransGen r i i := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hfar' : FarFloer.Signs.IsWindowData a b Q K circ lo hi ch q :=
    { isCompact := hfar.isCompact
      disjoint := hfar.disjoint
      subset := hfar.subset
      off := hfar.off
      meets := hfar.meets
      chart := hfar.chart
      quarter := hfar.quarter
      window := hfar.window
      separated := hfar.separated
      ends := hfar.ends
      passage := hfar.passage }
  -- every pair of families has its own source and target, read at the same position
  refine FarFloer.Signs.not_transGen_self_of_potential (a := a) (b := b)
    ⟨isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed,
      isClosed_iUnion_of_finite fun k => (isCompact_range (hb.continuous k)).isClosed⟩
    hadm hwQ hfar.off hfar.meets hfar.chart hfar.quarter
    (corner := fun i p => windowCount (lo p) (hi p) (pos i (circ p))) (ν := fun _ _ => 0) hinj
    (fun m n hmn => ?_) i
  obtain ⟨hne, k, l, z, f, hf, hfw, hnn⟩ := hr m n hmn
  obtain ⟨A, A', hA, hA', hjump⟩ := hf.lower
  have hclosed : ∀ k, IsClosed (circleSet (c k)) := fun k =>
    isClosed_iUnion_of_finite fun m => (isCompact_range ((hc k).continuous m)).isClosed
  set D := circleSet (c k) ∪ circleSet (c l)
  have hD : Disjoint D K := disjoint_union_left.2 ⟨hcK k, hcK l⟩
  have hsub : (univ \ (circleSet a ∪ circleSet b)) \ D ⊆
      (univ \ (circleSet a ∪ circleSet (c k))) \ circleSet (c l) :=
    fun u hu => ⟨⟨trivial, fun h => h.elim (fun h => hu.1.2 (Or.inl h))
      fun h => hu.2 (Or.inl h)⟩, fun h => hu.2 (Or.inr h)⟩
  have hconst : ∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ D,
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ D) u, f v = f u :=
    fun u hu v hv => hf.const u (hsub hu) v (connectedComponentIn_mono _ hsub hv)
  have hmem : ∀ (s : S) (t : ℝ), a (circ s) (Circle.exp t) ∈ K →
      a (circ s) (Circle.exp t) ∉ circleSet (c k) ∪ circleSet (c l) := fun s t hs h =>
    disjoint_left.1 hD h hs
  have hpass : HasEdgePassages a b q circ lo hi A A' f := fun p hp =>
    hfar'.passage D ((hclosed k).union (hclosed l)) hD f hconst p hp _ _
      (hjump _ _ (hmem p (hi p) (hfar.ends p hp).2)) (hjump _ _ (hmem p (lo p) (hfar.ends p hp).1))
  refine ⟨hne, f, hfw,
    fun v hv => hnn v (hsub ⟨hfar.off hv, fun h => disjoint_left.1 hD h (hfar.subset hv)⟩),
    fun u hu v hv huv => ?_, fun p hp => ?_⟩
  · rw [hconst u ⟨hfar.off hu, fun h => disjoint_left.1 hD h (hfar.subset hu)⟩ v
      (hfar.join _ hD u hu v hv huv)]
    simp
  · rw [hpass.sum_eq hp, windowCount_eq_of_exp_eq
      (exp_eq_of_mk_eq ha (hA.trans (hpar k m).symm) _),
      windowCount_eq_of_exp_eq (exp_eq_of_mk_eq ha (hA'.trans (hpar l n).symm) _),
      hwin k m p hp, hwin l n p hp]

variable [CompactSpace S] [Nonempty (Fin d)]

/-- **The copies in shifts.**  For all low graphs in the bands of `b` the generators of `(a, b)`
have copies, point by point in given neighbourhoods of the crossings and on the same circles, and
the non-negative triangle domains between copies of different generators form no cycle. -/
theorem exists_shiftEquivs (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hw : w.Finite) (hoff : w ⊆ univ \ (circleSet a ∪ circleSet b))
    (hadm : IsAdmissibleDiagram univ a b w) {G : Fin d → ℝ × ℝ → S}
    (hG : ∀ i, Isotopy.IsBand (G i)) (hGb : ∀ i s, b i (Circle.exp s) = G i (s, 0))
    (hGd : ∀ i j (p r : ℝ × ℝ), |p.2| < 1 → |r.2| < 1 → G i p = G j r → i = j)
    {U : S → Set S} (hU : ∀ p ∈ circleSet a ∩ circleSet b, U p ∈ 𝓝 p) :
    ∃ τ > 0, ∀ h : ι → Fin d → ℝ → ℝ, (∀ k i, Differentiable ℝ (h k i)) →
      (∀ k i, Periodic (h k i) (2 * π)) → (∀ k i s, |h k i s| < τ ∧ |deriv (h k i) s| < τ) →
      ∀ c : ι → Fin d → Circle → S, (∀ k, IsCurveFamily (c k)) →
      (∀ k i s, c k i (Circle.exp s) = G i (s, h k i s)) →
      ∃ e : ∀ k, ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ≃
          ↥(torus (range ∘ a) ∩ torus (range ∘ c k)),
        (∀ x, ∃ (σ : Equiv.Perm (Fin d)) (p : Fin d → S) (y : ι → Fin d → S),
          (∀ m, p m ∈ range (a m) ∩ range (b (σ m))) ∧
          (∀ k m, y k m ∈ range (a m) ∩ range (c k (σ m)) ∧ y k m ∈ U (p m)) ∧
          x.1 = SymmetricProductSpace.mk p ∧ ∀ k, (e k x).1 = SymmetricProductSpace.mk (y k)) ∧
        ∀ x, ¬ Relation.TransGen (fun x x' => x ≠ x' ∧ ∃ k l z f,
          IsTriangleDomain a (c k) (c l) (e k x).1 z (e l x').1 f ∧ (∀ u ∈ w, f u = 0) ∧
            ∀ u ∈ (univ \ (circleSet a ∪ circleSet (c k))) \ circleSet (c l), 0 ≤ f u) x x := by
  obtain ⟨Q, K, circ, lo, hi, ch, q, hwQ, hfar⟩ := exists_farData ha hb hab hw hoff
  obtain ⟨τ, hτ, htrans⟩ := exists_translate ha hb hab hG hGb hGd hfar hU
  refine ⟨τ, hτ, fun h hd hper hsmall c hc hGc => ?_⟩
  choose hcK T hT hTU hTidx using fun k => htrans (h k) (hd k) (hper k)
    (fun i s => (hsmall k i s).1) (fun i s => (hsmall k i s).2) (c k) (hc k) (hGc k)
  choose e he using fun k => exists_generatorEquiv (A := range ∘ a) (B := range ∘ b)
    (C := range ∘ c k) ha.disjoint (hc k).disjoint (hT k)
    fun p hp m => ⟨(hTidx k p hp m).1, (hTidx k p hp m).2.1⟩
  have hgen : ∀ z : ↥(torus (range ∘ a) ∩ torus (range ∘ b)),
      ∃ (σ : Equiv.Perm (Fin d)) (p : Fin d → S) (θ : Fin d → ℝ) (θ' : ι → Fin d → ℝ),
        SymmetricProductSpace.mk p = z.1 ∧ (∀ m, p m ∈ range (a m) ∩ range (b (σ m))) ∧
        (∀ m, a m (Circle.exp (θ m)) = p m) ∧
          ∀ k m, a m (Circle.exp (θ' k m)) = T k (p m) := by
    intro z
    obtain ⟨⟨p, hp, hpz⟩, r, hr, hrz⟩ := z.2
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r p).1 (hrz.trans hpz.symm)
    have hpb : ∀ m, p m ∈ range (b (σ m)) := fun m => by
      have hk : p m = r (σ m) := by rw [hσ]; rfl
      exact hk ▸ hr (σ m)
    have hθ : ∀ m, ∃ θ, a m (Circle.exp θ) = p m := fun m => by
      obtain ⟨u, hu⟩ := hp m
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      exact ⟨θ, hu⟩
    have hθ' : ∀ k m, ∃ θ, a m (Circle.exp θ) = T k (p m) := fun k m => by
      obtain ⟨u, hu⟩ := (hTidx k (p m) ⟨mem_iUnion.2 ⟨m, hp m⟩, mem_iUnion.2 ⟨σ m, hpb m⟩⟩ m).1
        (hp m)
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      exact ⟨θ, hu⟩
    choose θ hθ using hθ
    choose θ' hθ' using hθ'
    exact ⟨σ, p, θ, θ', hpz, fun m => ⟨hp m, hpb m⟩, hθ, hθ'⟩
  choose σ p θ θ' hpz hp hθ hθ' using hgen
  have hab' : ∀ z m, p z m ∈ circleSet a ∩ circleSet b := fun z m =>
    ⟨mem_iUnion.2 ⟨m, (hp z m).1⟩, mem_iUnion.2 ⟨σ z m, (hp z m).2⟩⟩
  refine ⟨e, fun x => ⟨σ x, p x, fun k => T k ∘ p x, hp x, fun k m => ⟨⟨?_, ?_⟩, ?_⟩,
    (hpz x).symm, fun k => he k x (p x) (fun m => (hp x m).1) (hpz x)⟩, fun x => ?_⟩
  · exact (hTidx k _ (hab' x m) m).1 (hp x m).1
  · exact (hTidx k _ (hab' x m) _).2.1 (hp x m).2
  · exact hTU k _ (hab' x m)
  · refine not_transGen_self_of_shifts ha hb hc hfar hwQ hcK hadm (pt := fun k x => (e k x).1)
      (pos := θ) (par := fun k x => θ' x k) (fun k x => ?_)
      (fun k x s hs => (hTidx k _ (hab' x (circ s)) (circ s)).2.2 _ _ (hθ x _) (hθ' x k _) s hs rfl)
      (fun x x' hxx => Subtype.ext ?_) (fun _ _ h => h) x
    · rw [funext (hθ' x k)]
      exact (he k x (p x) (fun m => (hp x m).1) (hpz x)).symm
    · rw [← hpz, ← hpz, ← funext (hθ x), ← funext (hθ x')]
      exact congrArg SymmetricProductSpace.mk (funext fun m => congrArg (a m)
        (eq_of_windowCount_eq hfar ha (fun l => (hθ x l).symm ▸ (hab' x l).2)
          (fun l => (hθ x' l).symm ▸ (hab' x' l).2) hxx m))

end FloerTheory.BorderedUniqueness

end
