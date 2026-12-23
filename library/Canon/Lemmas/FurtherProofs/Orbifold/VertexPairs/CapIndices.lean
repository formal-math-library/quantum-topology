/-
The numbers of the product of the disc and a two-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Indices
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Join.FlatRing
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidDisc

/-!
# Numbers of caps

Two bordisms are the product of the disc and a closed two-orbifold `S`: for one of them the boundary
comes in, and for the other one it goes out.  Their slices are the product of `S` and the circle.
Let `S` consist of two-spheres with three cone points, over which a flat bundle is twisted.  This
gives flat connections over both bordisms, with the same limits.  So for these limits the numbers of
both bordisms are not positive.

## Main result

* `FurtherProofs.Orbifold.Join.IsRing.exists_nonpos`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SliceType Join
open WebHomology (Turnover)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {S : Type}
  [TopologicalSpace S] [OrbifoldSpace J S] {T : MetricFrame J S 2} {G : QuaternionBundle T}
  {𝒮 : Type*} [SliceType 𝒮]

section

variable {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {X : Bordism N N'}
  {U : Set (ℝ × ℝ × S)} {e : ∀ i, ℝ × (datum (N i)).Slice → ℝ × ℝ × S}
  {e' : ∀ k, ℝ × (datum (N' k)).Slice → ℝ × ℝ × S}
  {m : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {m' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {a : OpenPartialHomeomorph X.Space (ℝ × ℝ × S)} {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (h : X.IsPart G.cylinder.cylinder U e e' m m' a R)
include h

omit [J.Boundaryless] in
/-- Models of a part of the product of the plane and `S`. -/
private theorem isPositive_and_isCovered (M : X.Model) :
    M.frame.IsPositive T.cylinder.cylinder a ∧
      M.bundle.IsCovered G.cylinder.cylinder.toMetricBundle a R := by
  have h1 := M.agreesAlong.symm.isPositive.trans h.isPositive
  have h2 := M.agreesAlong.symm.isCovered.trans h.isCovered
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h1 h2
  exact ⟨h1, h2⟩

variable [Finite ι] [Finite κ] (hG : ∀ i j x, G.curvature 0 i j x = 0)
  {x : ∀ i, (datum (N i)).CriticalClass} {y : ∀ k, (datum (N' k)).CriticalClass}
  (hx : ∀ i, ∃ s n b, ⟦b⟧ = x i ∧ ComesFrom G (datum (N i)).bundle s n b.1 ∧
    ∀ p, p.1 < -1 → (e i p).2.2 = s p.2 ∧ m i p = n p.2)
  (hy : ∀ k, ∃ s n b, ⟦b⟧ = y k ∧ ComesFrom G (datum (N' k)).bundle s n b.1 ∧
    ∀ p, 1 < p.1 → (e' k p).2.2 = s p.2 ∧ m' k p = n p.2)
include hG hx hy

/-- A part of the product of the plane and `S` has the flat connection which comes from `S`. -/
private theorem exists_isConstantAfter :
    ∃ (M : X.Model) (A : X.Space → PropertyP.FormSpace), M.bundle.IsFlat A ∧
      ∀ k, (M.ends.toEnd k).IsConstantAfter A
        ((Sum.rec x y : ∀ k, (Bordism.slice N N' k).CriticalClass) k) 0 := by
  obtain ⟨M, h1, h2⟩ := X.exists_model 1
  obtain ⟨h3, h4⟩ := isPositive_and_isCovered h M
  obtain ⟨B, A, hA, -⟩ := QuaternionBundle.exists_isBundleMap h3 h.map_mul h4
  have h5 (x : X.Space) : x ∈ a.source := h.source_eq ▸ mem_univ x
  refine ⟨M, A, ⟨⟨MetricBundle.isSmooth_iff.2 fun x => hA.isSmoothAt_shift (h5 x), hA.re_eq_zero⟩,
    fun i j x => ?_⟩, ?_⟩
  · have h6 := hA.curvature_eq_zero (h5 x) QuaternionBundle.isConnection_zero
      (QuaternionBundle.curvature_cylinder_eq_zero
        (QuaternionBundle.curvature_cylinder_eq_zero hG)) i j
    simpa using h6
  have key {N₀ : 𝒮} {ε : ℝ} (f : M.bundle.EndAt (datum N₀) ε) {s n b}
      (hb : ComesFrom G (datum N₀).bundle s n b) (hf : ∀ p, 0 < ε * p.1 →
        (a (f.map p)).2.2 = s p.2 ∧
          (lift p ∈ (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × (datum N₀).Slice))) →
            R (f.map p) = n p.2)) (p) (hp : 0 < ε * p.1) : A (f.map p) = liftForm (b p.2) := by
    refine hb (hA.comp_isIdentification (F'' := (datum N₀).bundle.cylinder) f.isIdentification) p
      ⟨(f.mem_source_map p).2 hp, h5 _⟩ ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_fst.const_mul ε)).mem_nhds hp] with q hq
      using hf q hq
  rintro (i | k)
  · obtain ⟨s, n, b, hb, hb', h6⟩ := hx i
    refine ⟨b, hb, fun t y ht => key (M.ends.endAt (.inl i)) hb' (fun p hp => ?_) (t, y) ht⟩
    obtain ⟨r, hr, h7⟩ := h1 i p (by linarith [show (0 : ℝ) < -1 * p.1 from hp])
    exact ⟨(congrArg (fun x => (a x).2.2) h7).trans ((congrArg (fun q => q.2.2)
      (h.incoming i (r, p.2) hr)).trans (h6 (r, p.2) hr).1), fun hp' => (congrArg R h7).trans
        (((h.eqOn_incoming i).apply (x := (r, p.2)) hr hp').trans (h6 (r, p.2) hr).2)⟩
  · obtain ⟨s, n, b, hb, hb', h6⟩ := hy k
    refine ⟨b, hb, fun t y ht => key (M.ends.endAt (.inr k)) hb' (fun p hp => ?_) (t, y) ht⟩
    obtain ⟨r, hr, h7⟩ := h2 k p (by linarith [show (0 : ℝ) < 1 * p.1 from hp])
    exact ⟨(congrArg (fun x => (a x).2.2) h7).trans ((congrArg (fun q => q.2.2)
      (h.outgoing k (r, p.2) hr)).trans (h6 (r, p.2) hr).1), fun hp' => (congrArg R h7).trans
        (((h.eqOn_outgoing k).apply (x := (r, p.2)) hr hp').trans (h6 (r, p.2) hr).2)⟩

/-- If flat connections are rigid, then the number of the limits of this connection is not
positive. -/
private theorem nonpos_of_isPart (hN : ∀ k, (Bordism.slice N N' k).term.IsRegular)
    (hN0 : ∀ k A y, (Bordism.slice N N' k).term.toFun A y = 0)
    (hX : ∀ M : X.Model, M.bundle.IsLocallyRigidOver univ) {c} (hc : X.HasIndices c) :
    c x y ≤ 0 := by
  obtain ⟨M, A, hA, hA'⟩ := exists_isConstantAfter h hG hx hy
  have h1 := M.ends.isCylindrical_of_term_eq_zero hN0
  refine QuaternionBundle.Ends.HasIndices.nonpos_of_curvature_eq_zero (W := M.ends)
    (c := fun z => c (fun i => z (.inl i)) fun k => z (.inr k)) (x := Sum.rec x y) hN hN0 rfl
    (fun A x => congrFun (congrFun (Perturbation.family_term 0 ()) A) x) hA.1 hA.2
    (fun a ha hd => ?_) hA' h1 (hc M h1.isAdapted)
  obtain ⟨f, hf⟩ := (hX M).exists_covForm_eq (hA.isFlatOver univ) ha fun i j x _ => hd i j x
  exact ⟨f, MetricBundle.isSmooth_iff.2 fun x => (hf x trivial).1, funext fun x =>
    (hf x trivial).2.2⟩

end

variable {η : Type} [Finite η] {K : η → 𝒮} {k : ∀ j, (datum (K j)).Slice → S × Circle}
  {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The numbers of the caps.**  For suitable limits the numbers of both products of the disc and
`S` are not positive. -/
theorem Join.IsRing.exists_nonpos (h : IsRing K G k n) (hG : ∀ i j x, G.curvature 0 i j x = 0)
    (hG' : ∀ x, (lift x : Cover J S) ∉ regular → G.IsTwistedAt x) {μ : Type*}
    {T₀ : MetricFrame (𝓡 2) Turnover 2} {q : μ → OpenPartialHomeomorph Turnover S}
    (hq : ∀ m, (q m).source = univ) (hqd : Pairwise (Function.onFun Disjoint fun m => (q m).target))
    (hqc : ⋃ m, (q m).target = univ) (hqT : ∀ m, T₀.IsPositive T (q m))
    (hK : ∀ j, (datum (K j)).term.IsRegular)
    (hK0 : ∀ j A y, (datum (K j)).term.toFun A y = 0) :
    ∃ ξ : ∀ j, (datum (K j)).CriticalClass,
      (∀ {C : Bordism (Sum.elim noSlice K) (Sum.elim noSlice noSlice)} {e e' m m' a R d},
        C.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < 1} e e' m m' a R →
        (∀ j p, p.1 < -1 → (e (.inr j) p).2.2 = (k j p.2).1 ∧ m (.inr j) p = n j p.2) →
        C.HasIndices d → ∀ x y, (∀ j, x (.inr j) = ξ j) → d x y ≤ 0) ∧
      ∀ {C : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice K)} {e e' m m' a R d},
        C.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < 1} e e' m m' a R →
        (∀ j p, 1 < p.1 → (e' (.inr j) p).2.2 = (k j p.2).1 ∧ m' (.inr j) p = n j p.2) →
        C.HasIndices d → ∀ x y, (∀ j, y (.inr j) = ξ j) → d x y ≤ 0 := by
  choose a ha ha' using h.exists_isFlat hG
  let b (j : η) : {b // (datum (K j)).term.IsCritical b} :=
    ⟨a j, (ha j).1, fun i y => by rw [(ha j).2, zero_add, hK0]; rfl⟩
  have hr {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {C : Bordism N N'} {e e' m m' a R}
      (hC : C.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < 1} e e' m m' a R) (M : C.Model) :
      M.bundle.IsLocallyRigidOver univ := by
    obtain ⟨h1, h2⟩ := isPositive_and_isCovered hC M
    exact Turnover.isLocallyRigidOver_univ hC.source_eq hC.target_eq h1 hq hqd hqc hqT fun x hx =>
      h2.isTwistedAt (hC.source_eq ▸ mem_univ x) (((hG' _ hx).cylinder _).cylinder _)
  refine ⟨fun j => ⟦b j⟧, fun {C e e' m m' a R d} hC he hd x y hx => ?_,
    fun {C e e' m m' a R d} hC he hd x y hy => ?_⟩
  · refine nonpos_of_isPart hC hG ?_ ?_ ?_ ?_ (hr hC) hd
    · rintro (i | j)
      exacts [i.elim, ⟨_, _, b j, (hx j).symm, ha' j, he j⟩]
    · rintro (i | i) <;> exact i.elim
    · rintro ((i | j) | (i | i))
      exacts [i.elim, hK j, i.elim, i.elim]
    · rintro ((i | j) | (i | i))
      exacts [i.elim, hK0 j, i.elim, i.elim]
  · refine nonpos_of_isPart hC hG ?_ ?_ ?_ ?_ (hr hC) hd
    · rintro (i | i) <;> exact i.elim
    · rintro (i | j)
      exacts [i.elim, ⟨_, _, b j, (hy j).symm, ha' j, he j⟩]
    · rintro ((i | i) | (i | j))
      exacts [i.elim, i.elim, i.elim, hK j]
    · rintro ((i | i) | (i | j))
      exacts [i.elim, i.elim, i.elim, hK0 j]

end FurtherProofs.Orbifold
