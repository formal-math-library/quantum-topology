/-
Regular terms of closed three-orbifolds in which balls round vertices are replaced by necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatSlices
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CollaredBalls
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Cone
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Necks
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.OneClass
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.VertexUnits

/-!
# Balls round vertices are replaced by necks

Balls round an even number of vertices are taken out of a closed three-orbifold, and their collars
are joined in pairs.  The equations of the critical connections change by a term which only depends
on the connection off the collars.  If it is regular, then the same term is regular for the new
orbifold.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsCarried.isRegular_of_necks`: balls with collars.
* `FurtherProofs.Orbifold.QuaternionBundle.AreVertexCollars.isRegular`: **the main component** of
  a crossing.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Metric

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open WebHomology (Turnover)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

section Necks

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N' : Type*} [TopologicalSpace N']
  [OrbifoldSpace I' N'] [MeasurableSpace N'] [BorelSpace N'] [CompactSpace N'] [T2Space N']
  {T : MetricFrame I N 3} {T' : MetricFrame I' N' 3} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {S : SliceTerm F} {S' : SliceTerm F'} {i : OpenPartialHomeomorph N N'}
  {K : Set N} {TS : MetricFrame (𝓡 2) Turnover 2}

/-- **Regular terms** remain regular if balls round vertices are replaced by necks, which join their
collars in pairs. -/
theorem SliceTerm.IsCarried.isRegular_of_necks (hS : S.IsCarried S' i K)
    (hi : F.IsIdentification F'.toMetricBundle i) (hr : S.IsRegular) {μ : Type*} [Finite μ]
    {D : Bool × μ → Set N} {w : Bool × μ → OpenPartialHomeomorph (ℝ × Turnover) N}
    {c : Bool × μ → ℝ} (h : AreCollared D w c) (hK : K = (⋃ k, D k ∪ (w k).target)ᶜ) {a : ℝ}
    (ha : a ≤ 0) (hO : i.source = (⋃ k, D k ∪ w k '' {p | a ≤ c k * p.1})ᶜ)
    (hw : ∀ k, TS.cylinder.IsPositive T (w k))
    (hF : ∀ k (p : ℝ × Turnover), (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular →
      F.toMetricBundle.IsTwistedAt (w k p))
    (hB : ∀ k, F.IsRigidOver (D k ∪ (w k).target))
    (hE : ∀ k (O : Set N), (∀ p, c k * p.1 < a - 1 → w k p ∈ O) →
      F.ExtendsUnits O (D k ∪ (w k).target))
    {Θ : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hΘ : F.IsFlatOver Kᶜ Θ)
    {n : μ → OpenPartialHomeomorph (ℝ × Turnover) N'} (hn : ∀ m, (n m).source = univ)
    (hnT : ∀ m, TS.cylinder.IsPositive T' (n m))
    (hnF : ∀ m (p : ℝ × Turnover), (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular →
      F'.toMetricBundle.IsTwistedAt (n m p))
    (hni : ∀ k (p : ℝ × Turnover), c k * p.1 < a → n k.2 p = i (w k p))
    (hnK : ∀ m, Disjoint (n m).target (i '' K)) (hnd : Pairwise (Disjoint on fun m => (n m).target))
    (hnU : i.target ∪ ⋃ m, (n m).target = univ) : S'.IsRegular := by
  have hQ : Kᶜ = ⋃ k, D k ∪ (w k).target := by rw [hK, compl_compl]
  -- balls with parts of their collars
  let V (J : Set ℝ) : Set N := ⋃ k, D k ∪ w k '' {p | c k * p.1 ∈ J}
  have hV {J J' : Set ℝ} (h : J ⊆ J') : V J ⊆ V J' :=
    iUnion_mono fun k => union_subset_union_right _ (image_mono fun p hp => h hp)
  have hVK {J : Set ℝ} : V J ⊆ Kᶜ := hQ ▸ iUnion_mono fun k => union_subset_union_right _
    (h.image_subset_target k _)
  have hx {t : ℝ} {x : N} (hxK : x ∈ Kᶜ) (hxV : x ∉ V (Ici t)) :
      ∃ k p, c k * p.1 < t ∧ w k p = x := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hQ.le hxK)
    have h1 : x ∉ D k ∪ w k '' {p | c k * p.1 ∈ Ici t} := fun h => hxV (mem_iUnion_of_mem k h)
    obtain ⟨p, -, rfl⟩ := (w k).image_source_eq_target.ge (hk.resolve_left fun h => h1 (.inl h))
    exact ⟨k, p, not_le.1 fun h => h1 (.inr ⟨p, h, rfl⟩), rfl⟩
  have hx' {k : Bool × μ} {p : ℝ × Turnover} (hp : c k * p.1 < a - 1) : w k p ∉ V (Ici (a - 1)) :=
    fun h' => hp.not_ge ((h.mem_iUnion_iff (by linarith)).1 h')
  have hOV : i.source = (V (Ici a))ᶜ := hO
  have hs : IsSurgery i Kᶜ (⋃ m, (n m).target) := by
    refine ⟨hS.isClosed.isOpen_compl, isOpen_iUnion fun m => (n m).open_target, hnU,
      fun {x} hxi => ⟨fun h1 hxK => ?_, fun h1 => ?_⟩⟩
    · obtain ⟨m, hm⟩ := mem_iUnion.1 h1
      exact disjoint_left.1 (hnK m) hm ⟨x, hxK, rfl⟩
    · obtain ⟨k, p, hp, rfl⟩ := hx h1 (hOV.le hxi)
      rw [← hni k p hp]
      exact mem_iUnion_of_mem k.2 ((n k.2).map_source (hn k.2 ▸ mem_univ p))
  have hU : IsOpen (V (Ioi (a - 1))) := isOpen_iUnion fun k =>
    h.isOpen_union k (isOpen_Ioi.preimage (continuous_const.mul continuous_fst))
  have hOi : closure (V (Ici (a - 1)))ᶜ ⊆ i.source := by
    rw [hOV]
    exact (closure_minimal (compl_subset_compl.2 (hV Ioi_subset_Ici_self)) hU.isClosed_compl).trans
      (compl_subset_compl.2 (hV (Ici_subset_Ioi.2 (by linarith))))
  have hOK : (V (Ici (a - 1)))ᶜ ∪ Kᶜ = univ :=
    eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun h h' => h (hVK h')
  have hP : F.IsLocallyRigidOver ((V (Ici (a - 1)))ᶜ ∩ Kᶜ) := by
    have h1 : (V (Ici (a - 1)))ᶜ ∩ Kᶜ = ⋃ k, w k '' {p | 1 - a < -c k * p.1} := by
      refine subset_antisymm (fun x hxV => ?_) (iUnion_subset fun k => ?_)
      · obtain ⟨k, p, hp, rfl⟩ := hx hxV.2 hxV.1
        exact mem_iUnion_of_mem k ⟨p, (by linarith : 1 - a < -c k * p.1), rfl⟩
      · rintro _ ⟨p, hp : 1 - a < -c k * p.1, rfl⟩
        exact ⟨hx' (by linarith),
          hQ.ge (mem_iUnion_of_mem k (.inr ((w k).map_source (h.mem_source k p))))⟩
    rw [h1]
    exact .iUnion (fun k => (Turnover.isRigidOver_half (h.source_eq k) (hw k) (hF k)
      (by rw [neg_mul_neg, h.mul_self]) _).isLocallyRigidOver) fun k l hkl =>
        (h.disjoint hkl).mono (subset_union_of_subset_right (h.image_subset_target k _) _)
          (subset_union_of_subset_right (h.image_subset_target l _) _)
  have hE' : F.ExtendsUnits (V (Ici (a - 1)))ᶜ Kᶜ := by
    rw [hQ]
    exact .iUnion (fun k => (hB k).isOpen) h.disjoint fun k => hE k _ fun p => hx'
  have hR : F.IsLocallyRigidOver Kᶜ := by
    rw [hQ]
    exact .iUnion (fun k => (hB k).isLocallyRigidOver) h.disjoint
  exact hS.isRegular hi hs disjoint_compl_right hOi hOK hP hE' hΘ hR (.iUnion (fun m =>
    (Turnover.isRigidOver_collar (hn m) (hnT m) (hnF m)).isLocallyRigidOver) hnd) hr

end Necks

namespace QuaternionBundle.AreVertexCollars

variable {X X₀ Y ι : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X] [TopologicalSpace X₀]
  [OrbifoldSpace I X₀] [MeasurableSpace X₀] [BorelSpace X₀] [CompactSpace X₀] [T2Space X₀]
  [ConnectedSpace X₀] [TopologicalSpace Y] [OrbifoldSpace I Y] [Finite ι] [Nonempty Turnover]
  [OrbifoldSpace (𝓡 2) (Σ _ : ι, Turnover)] {T : MetricFrame I X 3} {T₀ : MetricFrame I X₀ 3}
  {TY : MetricFrame I Y 3} {TS : MetricFrame (𝓡 2) (Σ _ : ι, Turnover) 2}
  {F : QuaternionBundle T} {F₀ : QuaternionBundle T₀} {FY : QuaternionBundle TY}
  {G : QuaternionBundle TS} {S : SliceTerm F} {S₀ : SliceTerm F₀}
  {φ : Bool × ι → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (EuclideanSpace ℝ (Fin 3))
    (Cover I X) ∞} {R : Bool × ι → ℝ} {r : ℝ → ℝ}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) X}
  {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) Y} {Ψ : X ≃ Y}

/-- **The main component** of a crossing has a regular term.  The map `i` carries the complement of
the balls with parts of their collars into this component, and it carries the given term `S`, which
only depends on the connection off the collars. -/
theorem isRegular (h : F.AreVertexCollars φ R u r) (hr : Continuous r)
    (hΨ : Join.IsFrameCrossing TS T TY u v Ψ) (hX : IsSharp I X)
    {TC : MetricFrame (𝓡 2) Turnover 2}
    (hTC : ∀ m, TC.IsPositive TS (summand (fun _ : ι => Turnover) m))
    (hG : ∀ p, (lift p : Cover (𝓡 2) (Σ _ : ι, Turnover)) ∉ regular → G.IsTwistedAt p)
    (hGv : ∃ m, G.cylinder.IsCovered FY.toMetricBundle (v true) m)
    {p : OpenPartialHomeomorph X₀ Y} (hp : p.source = univ)
    (hpF : F₀.AgreesAlong FY.toMetricBundle p) (hp' : IsClosed p.target)
    {i : OpenPartialHomeomorph X X₀} (hi : F.IsIdentification F₀.toMetricBundle i) {a : ℝ}
    (ha : -1 ≤ a) (ha' : a ≤ 0)
    (hia : i.source = (⋃ k, (fun z => (proj (φ k z) : X)) '' ball 0 (R k / 2) ∪
      collarPart u k '' {p | a ≤ cond k.1 1 (-1) * p.1})ᶜ)
    (hip : ∀ y ∈ i.source, p (i y) = Ψ y)
    (hS : S.IsCarried S₀ i (⋃ k, (fun z => (proj (φ k z) : X)) '' ball 0 (R k / 2) ∪
      (collarPart u k).target)ᶜ)
    (hF : ∀ x ∈ singularSet I X, F.IsTwistedAt x) {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : S.IsCritical A) (hSr : S.IsRegular) : S₀.IsRegular := by
  have hD := h.areCollared hΨ.isPair
  have hx₀ (x : X₀) : x ∈ p.source := hp ▸ mem_univ x
  have hpi {x y : X₀} (hxy : p x = p y) : x = y := p.injOn (hx₀ x) (hx₀ y) hxy
  have : ConnectedSpace Turnover := Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  -- the larger balls
  have hρ (k : Bool × ι) : 0 < R k * ⨆ t, r t :=
    mul_pos (h.isVertexChart k).pos ((h.mem_Ioo 0).1.trans (h.lt_iSup 0))
  have hρR (k : Bool × ι) : R k * ⨆ t, r t ≤ R k :=
    mul_le_of_le_one_right (h.isVertexChart k).pos.le (ciSup_le fun t => (h.mem_Ioo t).2.le)
  -- the collars
  have hwT (k : Bool × ι) : TC.cylinder.IsPositive T (collarPart u k) :=
    ((hTC k.2).prod contDiffOn_id contDiffOn_id fun t _ => by
      show 0 < deriv id t
      simp).trans (hΨ.isPositive k.1)
  have hwi {k : Bool × ι} {z : ℝ × Turnover} (hz : cond k.1 1 (-1) * z.1 < a) :
      collarPart u k z ∈ i.source := hia.ge fun h1 => hz.not_ge ((hD.mem_iUnion_iff ha').1 h1)
  have hwv {k : Bool × ι} {z : ℝ × Turnover} (hz : cond k.1 1 (-1) * z.1 < a) :
      Ψ (collarPart u k z) = v true (z.1, ⟨k.2, z.2⟩) := by
    obtain ⟨b, m⟩ := k
    cases b
    · exact hΨ.apply_of_pos false z.1 _ (by linarith [show -1 * z.1 < a from hz])
    · exact hΨ.apply_of_nonpos true z.1 _ (by linarith [show 1 * z.1 < a from hz])
  -- the necks
  choose n hn hpn hnT hnF hni hnK using fun m => hΨ.exists_neck hGv
    (q := summand (fun _ : ι => Turnover) m) rfl (hTC m) hp hpF hp' (O := i.source) hip
    fun b x s hx => hwi (k := (b, m)) (z := (x, s)) (hx.trans_le ha)
  have hK (b : Bool) : (u b).target ⊆ ⋃ k, (fun z => (proj (φ k z) : X)) '' ball 0 (R k / 2) ∪
      (collarPart u k).target := fun x hx => by
    obtain ⟨⟨t, m, s⟩, -, rfl⟩ := (u b).image_source_eq_target.ge hx
    exact mem_iUnion_of_mem (b, m) (.inr ((collarPart u (b, m)).map_source
      (hD.mem_source (b, m) (t, s))))
  refine hS.isRegular_of_necks hi hSr hD rfl ha' hia hwT (fun k z hz => ?_) (fun k => ?_)
    (fun k O hO => ?_) (hA.isFlatOver hS.isClosed hS.dependsOn disjoint_compl_right) hn hnT
    (fun m z hz => hnF m z.1 z.2 ?_) (fun k z hz => ?_) (fun m => hnK m _ ?_ fun b => ?_)
    (fun m m' hm => ?_) ?_
  · exact hF _ fun W hW hW' => hz (((hwT k).lift_mem_regular_iff (hD.mem_source k z)).1
      (hX _ ⟨W, hW, hW'⟩)).2
  · rw [h.union_target_eq hr hΨ.isPair k]
    exact (h.isVertexChart k).isRigidOver hX (hρ k) (hρR k) fun x _ hx _ => hF x hx
  · rw [h.union_target_eq hr hΨ.isPair k]
    refine (h.isVertexChart k).extendsUnits (a := R k * r (1 - a))
      (mul_pos (h.isVertexChart k).pos (h.mem_Ioo _).1).le
      (mul_lt_mul_of_pos_left (h.lt_iSup _) (h.isVertexChart k).pos) (hρR k) fun z hz haz => ?_
    obtain ⟨p, hp, hpz⟩ := h.exists_collarPart_eq hr k haz (mem_ball_zero_iff.1 hz)
    exact hpz ▸ hO p (by linarith)
  · exact (hG _ fun h1 => hz (((hTC m).lift_mem_regular_iff (mem_univ z.2)).1 h1)).cylinder z.1
  · exact hpi ((hpn k.2 z.1 z.2).trans ((hip _ (hwi hz)).trans (hwv hz)).symm)
  · exact hia ▸ compl_subset_compl.2 (iUnion_mono fun k =>
      union_subset_union_right _ (hD.image_subset_target k _))
  · exact disjoint_compl_left.mono_right (hK b)
  · refine disjoint_left.2 fun x hx hx' => hm ?_
    obtain ⟨z, -, rfl⟩ := (n m).image_source_eq_target.ge hx
    obtain ⟨z', -, hz'⟩ := (n m').image_source_eq_target.ge hx'
    have h1 := (hpn m' z'.1 z'.2).symm.trans ((congrArg p hz').trans (hpn m z.1 z.2))
    have h2 := (v true).injOn (hΨ.isPair'.mem_source _ _) (hΨ.isPair'.mem_source _ _) h1
    exact (congrArg (fun z => z.2.1) h2).symm
  · have hm {x : X} {m : ι} : x ∈ ballPair (fun k => φ k) R m ↔
        (∃ c, x ∈ (fun z => (proj (φ (c, m) z) : X)) '' ball 0 (R (c, m) / 2)) ∨
          ∃ s, u false (0, ⟨m, s⟩) = x := by
      rw [← h.union_eq_ballPair, mem_union, mem_iUnion, ← range_comp]
      exact Iff.rfl
    have h1 (m : ι) : Disjoint p.target (Ψ '' ballPair (fun k => φ k) R m) := by
      by_contra h2
      obtain ⟨y, hy⟩ : i.source.Nonempty := hia ▸ (hD.isConnected_compl ha').nonempty
      have ht : IsPreconnected p.target := by
        rw [← p.image_source_eq_target, hp]
        exact isPreconnected_univ.image _ (hp ▸ p.continuousOn)
      obtain ⟨y', hy', h3⟩ := ht.subset_isClopen (h.isClopen_image hΨ m) (not_disjoint_iff.1 h2)
        (hip y hy ▸ p.map_source (hx₀ (i y)))
      obtain rfl := Ψ.injective h3
      refine hia.le hy ?_
      rcases hm.1 hy' with ⟨b, hb⟩ | ⟨s, rfl⟩
      · exact mem_iUnion_of_mem (b, m) (.inl hb)
      · exact mem_iUnion_of_mem (false, m) (.inr ⟨(0, s), by simpa using ha', rfl⟩)
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, hy⟩ := Ψ.surjective (p x)
    have hyb (m : ι) : y ∉ ballPair (fun k => φ k) R m := fun h2 =>
      disjoint_left.1 (h1 m) (p.map_source (hx₀ x)) ⟨y, h2, hy⟩
    by_cases hyi : y ∈ i.source
    · exact .inl (hpi ((hip y hyi).trans hy) ▸ i.map_source hyi)
    obtain ⟨⟨b, m⟩, hb | ⟨⟨t, s⟩, -, rfl⟩⟩ := mem_iUnion.1 (not_not.1 fun h2 => hyi (hia.ge h2))
    · exact (hyb m (hm.2 (.inl ⟨b, hb⟩))).elim
    have ht : cond b 1 (-1) * t ≤ 0 := not_lt.1 fun ht =>
      hyb m (hm.2 (.inl ⟨b, (hD.mem_iff (b, m) (t, s)).2 ht⟩))
    refine .inr (mem_iUnion_of_mem m ?_)
    rw [← hpi ((hpn m t s).trans (Eq.trans ?_ hy))]
    · exact (n m).map_source (hn m ▸ mem_univ _)
    cases b
    · have ht' : 0 ≤ t := by linarith [show -1 * t ≤ 0 from ht]
      refine (hΨ.apply_of_pos false t _ (ht'.lt_of_ne ?_)).symm
      rintro rfl
      exact hyb m (hm.2 (.inr ⟨s, rfl⟩))
    · exact (hΨ.apply_of_nonpos true t _ (by linarith [show 1 * t ≤ 0 from ht])).symm

end QuaternionBundle.AreVertexCollars

end FurtherProofs.Orbifold
