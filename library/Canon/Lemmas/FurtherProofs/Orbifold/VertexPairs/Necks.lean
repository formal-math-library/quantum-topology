/-
Necks of orbifolds which are cut along two copies of a surface and glued again crosswise.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Given

/-!
# Necks of crossings

An orbifold is cut along two copies of a surface and glued again crosswise.  The outer sides of the
two collars form a neck of the new orbifold.  It lies in every component which the outer sides meet.

## Main result

* `FurtherProofs.Orbifold.Join.IsFrameCrossing.exists_neck`
-/

open scoped Manifold ContDiff
open Set

namespace FurtherProofs.Orbifold.Join.IsFrameCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {n : ℕ} {S C : Type*} [TopologicalSpace S] [OrbifoldSpace I' S] [TopologicalSpace C]
  [OrbifoldSpace I' C] [PreconnectedSpace C] {Y Y' N : Type*} [TopologicalSpace Y]
  [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y'] [TopologicalSpace N]
  [OrbifoldSpace I N] {TS : MetricFrame I' S n} {TC : MetricFrame I' C n}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)} {T₀ : MetricFrame I N (n + 1)}
  {G : QuaternionBundle TS} {F' : QuaternionBundle T'} {F₀ : QuaternionBundle T₀}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'}

/-- **The neck** over the component `C` of the surface `S`, in the component `N` of the new
orbifold.  The map `i` carries the part `O` of the old orbifold into `N`. -/
theorem exists_neck (h : IsFrameCrossing TS T T' u v Ψ)
    (hG : ∃ m, G.cylinder.IsCovered F'.toMetricBundle (v true) m) {q : OpenPartialHomeomorph C S}
    (hq : q.source = univ) (hqT : TC.IsPositive TS q) {p : OpenPartialHomeomorph N Y'}
    (hp : p.source = univ) (hpF : F₀.AgreesAlong F'.toMetricBundle p) (hp' : IsClosed p.target)
    {O : Set Y} {i : Y → N} (hi : ∀ y ∈ O, p (i y) = Ψ y)
    (hO : ∀ b x s, cond b 1 (-1) * x < -1 → u b (x, q s) ∈ O) :
    ∃ w : OpenPartialHomeomorph (ℝ × C) N, w.source = univ ∧
      (∀ x s, p (w (x, s)) = v true (x, q s)) ∧ TC.cylinder.IsPositive T₀ w ∧
      (∀ x s, G.cylinder.IsTwistedAt (x, q s) → F₀.toMetricBundle.IsTwistedAt (w (x, s))) ∧
      (∀ b x s, cond b 1 (-1) * x < -1 → w (x, s) = i (u b (x, q s))) ∧
      ∀ K ⊆ O, (∀ b, Disjoint K (u b).target) → Disjoint w.target (i '' K) := by
  have hv (z : ℝ × S) : z ∈ (v true).source := h.isPair'.mem_source true z
  have hqs (s : C) : s ∈ q.source := hq ▸ mem_univ s
  -- the outer sides
  have h1 (b : Bool) {x : ℝ} (hx : cond b 1 (-1) * x < -1) (s : C) :
      p (i (u b (x, q s))) = v true (x, q s) := by
    rw [hi _ (hO b x s hx)]
    cases b
    · exact h.apply_of_pos false x _ (by linarith [show -1 * x < -1 from hx])
    · exact h.apply_of_nonpos true x _ (by linarith [show 1 * x < -1 from hx])
  -- the neck lies in the component
  have hc : Continuous fun z : ℝ × C => v true (z.1, q z.2) :=
    (continuousOn_univ.1 (h.isPair'.source_eq true ▸ (v true).continuousOn)).comp
      (continuous_fst.prodMk ((continuousOn_univ.1 (hq ▸ q.continuousOn)).comp continuous_snd))
  have h2 (z : ℝ × C) : v true (z.1, q z.2) ∈ p.target := by
    have h3 : (fun z : ℝ × C => v true (z.1, q z.2)) ⁻¹' p.target = univ :=
      IsClopen.eq_univ ⟨hp'.preimage hc, p.open_target.preimage hc⟩ ⟨(-2, z.2), by
        rw [mem_preimage, ← h1 true (by norm_num) z.2]
        exact p.map_source (hp ▸ mem_univ _)⟩
    exact h3.ge (mem_univ z)
  let w : OpenPartialHomeomorph (ℝ × C) N :=
    (((OpenPartialHomeomorph.refl ℝ).prod q).trans (v true)).trans p.symm
  have hws : w.source = univ := eq_univ_of_forall fun z => ⟨⟨⟨mem_univ _, hqs z.2⟩, hv _⟩, h2 z⟩
  have hpw (x : ℝ) (s : C) : p (w (x, s)) = v true (x, q s) := p.right_inv (h2 (x, s))
  have hpi {y z : N} (hyz : p y = p z) : y = z := p.injOn (hp ▸ mem_univ _) (hp ▸ mem_univ _) hyz
  refine ⟨w, hws, hpw, ((hqT.prod contDiffOn_id contDiffOn_id fun t _ => ?_).trans
    (h.isPositive' true)).trans hpF.isPositive.symm, fun x s hs => ?_,
    fun b x s hx => hpi ((hpw x s).trans (h1 b hx s).symm), fun K hK hKu => ?_⟩
  · show 0 < deriv id t
    rw [deriv_id]
    exact one_pos
  · refine hpF.isCovered.isTwistedAt (hp ▸ mem_univ _) ?_
    rw [hpw]
    obtain ⟨m, hm⟩ := hG
    refine hm.symm.isTwistedAt ((v true).map_source (hv _)) ?_
    rwa [(v true).left_inv (hv _)]
  · rw [disjoint_right]
    rintro _ ⟨y, hy, rfl⟩ hyw
    obtain ⟨⟨x, s⟩, -, hxs⟩ := w.image_source_eq_target.ge hyw
    have h3 := (congrArg p hxs).symm.trans (hpw x s)
    rw [hi y (hK hy)] at h3
    have hu (b : Bool) : u b (x, q s) ≠ y := fun h4 =>
      disjoint_left.1 (hKu b) hy (h4 ▸ (u b).map_source (h.isPair.mem_source b _))
    rcases le_or_gt x 0 with hx | hx
    · exact hu true (Ψ.injective ((h.apply_of_nonpos true x _ hx).trans h3.symm))
    · exact hu false (Ψ.injective ((h.apply_of_pos false x _ hx).trans h3.symm))

end FurtherProofs.Orbifold.Join.IsFrameCrossing
