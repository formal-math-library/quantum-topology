/-
Rigid parts of four-orbifolds which join the balls round vertices in pairs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CollaredBalls
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Cone
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Necks
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.TubeParts

/-!
# Rigid parts for balls round vertices

A four-orbifold consists of the product of the line and a three-orbifold without the middles of the
collars round its vertices, and of tubes which join the collars in pairs.  Off the static part flat
connections are rigid: over the products of the line and the balls, and over the tubes.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.hasRigidParts`
-/

open scoped Manifold ContDiff
open Set Function Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.WebHomology (Turnover)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The product of the line and a map which keeps the orientation. -/
theorem MetricFrame.IsPositive.prod_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ}
    {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}
    (h : T'.IsPositive T j) :
    T'.cylinder.IsPositive T.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) :=
  h.prod contDiffOn_id contDiffOn_id fun t _ => (deriv_id t).symm ▸ one_pos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁}
  {κ : Type*} {L : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {W : F₁.Ends L ε}
  {τ : (M → FormSpace) → M → FormSpace} {N : SliceDatum (𝓡 3)} {ι : Type*}
  {φ : Bool × ι → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
    (EuclideanSpace ℝ (Fin 3)) (Cover (𝓡 3) N.Slice) ∞} {R : Bool × ι → ℝ}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) N.Slice} {r : ℝ → ℝ}
  [OrbifoldSpace (𝓡 2) (Σ _ : ι, Turnover)] {S : MetricFrame (𝓡 2) (Σ _ : ι, Turnover) 2}
  {S₀ : MetricFrame (𝓡 2) Turnover 2} {G : QuaternionBundle S} {Y' : Type*} [TopologicalSpace Y']
  [OrbifoldSpace (𝓡 3) Y'] {T' : MetricFrame (𝓡 3) Y' 3} {F' : QuaternionBundle T'}
  {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) Y'} {Ψ : N.Slice ≃ Y'}
  {j j₀ : OpenPartialHomeomorph (ℝ × N.Slice) M} {O K : Set N.Slice} {e : Bool → κ}
  {i : ∀ b, N.Slice → (L (e b)).Slice} {k : ι → OpenPartialHomeomorph (ℝ × ℝ × Turnover) M}
  {γ : ℝ → ℝ} {f : Bool} {p : OpenPartialHomeomorph (L (e f)).Slice Y'}

/-- **Rigid parts.**  The balls round the vertices of `N` and their collars `u` are joined by the
tubes `k`.  At the end `e f` of the static part the tubes are necks of the component `p` of the
crossing. -/
theorem QuaternionBundle.AreVertexCollars.hasRigidParts (h : N.bundle.AreVertexCollars φ R u r)
    (hΨ : Join.IsFrameCrossing S N.frame T' u v Ψ)
    (hS : ∀ i, S₀.IsPositive S (summand (fun _ => Turnover) i))
    (hG : ∀ p, (lift p : Cover (𝓡 2) (Σ _ : ι, Turnover)) ∉ regular → G.IsTwistedAt p)
    (hGv : ∃ m, G.cylinder.IsCovered F'.toMetricBundle (v true) m)
    (ht : ∀ y ∈ singularSet (𝓡 3) N.Slice, N.bundle.IsTwistedAt y)
    (hW : W.HasStaticPart τ N j O K e i)
    (hM : IsTubed j₀ (fun k => (fun z => (proj (φ k z) : N.Slice)) '' ball 0 (R k / 2))
      (collarPart u) k)
    (hK : K = (⋃ k, (fun z => (proj (φ k z) : N.Slice)) '' ball 0 (R k / 2) ∪
      (collarPart u k).target)ᶜ)
    (hO : O = (⋃ k, (fun z => (proj (φ k z) : N.Slice)) '' ball 0 (R k / 2) ∪
      collarPart u k '' {p | -1 ≤ cond k.1 1 (-1) * p.1})ᶜ)
    (hγ : Surjective γ) (hj : ∀ t y, j (t, y) = j₀ (γ t, y))
    (hjF : N.bundle.cylinder.AgreesAlong F₁.toMetricBundle j₀)
    (hk : ∀ m, S₀.cylinder.cylinder.IsPositive T₁ (k m))
    (hkF : ∀ m (p : ℝ × ℝ × Turnover), (lift p.2.2 : Cover (𝓡 2) Turnover) ∉ regular →
      F₁.IsTwistedAt (k m p))
    (hp : p.source = univ) (hpF : (L (e f)).bundle.AgreesAlong F'.toMetricBundle p)
    (hp' : IsClosed p.target) (hpi : ∀ y ∈ O, p (i f y) = Ψ y) :
    ∃ Z : ι → Set M, W.HasRigidParts j K (e f) Z := by
  have hD := h.areCollared hΨ.isPair
  have h1 (m) (b) (x : ℝ) (s) (hx : cond b 1 (-1) * x < -1) :
      u b (x, summand (fun _ => Turnover) m s) ∈ O := hO.ge fun h1 =>
    hx.not_ge ((hD.mem_iUnion_iff (a := -1) (by norm_num) (k := (b, m)) (p := (x, s))).1 h1)
  choose n hn _ hnT hnF hni hnK using fun m => hΨ.exists_neck hGv
    (q := summand (fun _ => Turnover) m) rfl (hS m) hp hpF hp' (O := O) (i := i f) hpi (h1 m)
  refine ⟨_, hW.hasRigidParts hM (c := fun b => cond b 1 (-1)) (f := f) (TS := S₀) (by simp)
    hD.mem_iff hK hO hγ hj hjF.isPositive (fun b => (hS b.2).prod_refl.trans (hΨ.isPositive b.1)) hk
    hkF (fun b => ?_) hn hnT (fun m p hp => hnF m _ _ ?_) (fun b m p => hni m b _ _)
    fun m => hnK m _ ?_ ?_⟩
  · have h2 := (h.isVertexChart b).pos
    rw [← range_id]
    refine (h.isVertexChart b).isRigidOver_image IsNearlyDouble.isSharp (half_pos h2)
      (half_le_self h2.le) hjF.isPositive contDiff_id (fun t => (deriv_id t).symm ▸ one_pos)
      (fun q hq => hM.source_left.ge fun b' s hs => ?_) fun q hq hq' _ => ?_
    · obtain rfl : b' = b := hD.disjoint.eq (not_disjoint_iff.2 ⟨_, .inr
        ((collarPart u b').map_source (hD.mem_source b' (0, s))), .inl (hs ▸ hq.2)⟩)
      exact hM.notMem_ball b' s (hs ▸ hq.2)
    · refine hjF.isCovered.symm.isTwistedAt (j₀.map_source hq) ?_
      rw [j₀.left_inv hq]
      exact (ht _ hq').cylinder q.1
  · exact (hG _ fun h2 => hp (((hS m).lift_mem_regular_iff (mem_univ p.2)).1 h2)).cylinder p.1
  · rw [hK, hO]
    exact compl_subset_compl.2 (iUnion_mono fun k => union_subset_union_right _
      (hD.image_subset_target k _))
  · refine fun b => disjoint_left.2 fun y hy hy' => hK.le hy ?_
    obtain ⟨⟨x, s⟩, -, rfl⟩ := (u b).image_source_eq_target.ge hy'
    exact mem_iUnion.2 ⟨(b, s.1), .inr ((collarPart u (b, s.1)).map_source
      (hD.mem_source _ (x, s.2)))⟩

end FurtherProofs.Orbifold
