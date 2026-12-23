/-
The slices of a disjoint union of a closed three-manifold and spheres with Hopf links.
-/
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LinedParts
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Ring
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Proofs.Copies
import Canon.Lemmas.FurtherProofs.SingularDetection.TorusCrossing
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSum

/-!
# The slices of a sum with Hopf links

The sum consists of slices if the manifold and the three-sphere do so.  The product of the tori and
the circle consists of copies of one three-torus.

## Main definitions

* `FurtherProofs.TightWeb.torusCopy`: the coordinates of the copies.
* `FurtherProofs.TightWeb.torusCopyMark`: the isomorphisms of the fibres.

## Main results

* `FurtherProofs.TightWeb.IsHopfSum.isDivision`: the slices of the sum.
* `FurtherProofs.TightWeb.IsHopfSum.isRing`: the copies of the three-torus.
-/

open Set Filter Function
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FurtherProofs

open Orbifold OrbifoldSpace
open FarTopology.Excision (torusAngles)
open InstantonKnot (IsLineOf)
open Manifold (FlatTorus)

/-- **Points over a window** are regular if the orbifold has all regular points. -/
theorem Orbifold.MetricBundle.IsWindow.mem_regular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame I' N n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
    {G : InstantonKnot.MetricBundle S V} {e : N → X} (h : F.IsWindow G e) (hX : IsSharp I X) :
    (proj : Cover I X → X) ⁻¹' range e ⊆ regular := by
  rintro y ⟨x, hx⟩
  obtain ⟨j, h1, rfl, h2, -⟩ := h.exists_sheet hx.symm
  refine hX _ ⟨j.target, j.open_target.mem_nhds (j.map_source h1), fun z hz w hw hzw => ?_⟩
  rw [← j.right_inv hz, ← j.right_inv hw, h2 _ (j.map_target hz), h2 _ (j.map_target hw)] at hzw
  exact j.symm.injOn hz hw (h.isOpenEmbedding.injective hzw)

namespace TightWeb

variable {ι Y : Type} [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
  {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
  {F₀ : QuaternionBundle T₀} [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y]
  {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {A K : InstantonKnot.FloerSlice}
  {P : A.Space → Matrix (Fin 2) (Fin 2) ℂ}
  {U : ι → (Circle × Circle) × ℝ → A.Space} {a : A.Space → Y}
  {b : ι → OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y} {N L : FloerSlice}

/-- **The sum consists of slices**: copies of the slice of the three-sphere, and the manifold. -/
theorem IsHopfSum.isDivision (hY : IsHopfSum F₀ A.marked.orientation P U F a b u)
    (hs : IsSharp (𝓡 3) Y) (hP : IsLineOf (𝓡 3) A.marked.curve P) {H : FloerSlice}
    {a₁ : H.Space → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {m₁ : H.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hH : IsDivision (fun _ : Unit => H) F₀ (fun _ => a₁) fun _ => m₁) {φ : A.Space ≃ₜ N.Space}
    {e : N.Generator ≃ A.Generator} (hN : N.IsCopy A φ e) :
    IsDivision (Sum.elim (fun _ : ι => H) fun _ : Unit => N) F
      (Sum.rec (fun i x => b i (a₁ x)) fun _ x => a (φ.symm x))
      (Sum.rec (fun _ => m₁) fun _ x => (A.turn P (φ.symm x)).symm) := by
  obtain ⟨TZ, FZ, hTZ, hFZ, hw⟩ := hY.isWindow
  have hA := A.isLineBy_turn (A.isOfLine hP)
  have hp : A.frame.IsPositive TZ (.refl A.Space) :=
    A.isOriented.isPositive hTZ contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn
      fun x _ => Manifold.Orientation.preservesAt_id _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (i | i) x
    · exact MetricBundle.AgreesAt.comp_isCoveredAt ((hY.agreesAlong i).agreesAt
        (hY.source_eq i ▸ mem_univ (a₁ x))) (hH.isCoveredAt () x)
    · have : Nonempty A.Space := ⟨φ.symm x⟩
      obtain ⟨J, W, h1, h2, h3, -, h4⟩ := QuaternionBundle.exists_isCovered_of_isLineBy hN.isWindow
        hw (hN.regular_eq ▸ subset_univ _) (hw.mem_regular hs) hA hFZ hp fun _ _ => rfl
      have h5 (z : N.Space) := φ.apply_symm_apply z ▸ h2 (φ.symm z) (mem_univ _)
      obtain rfl : W = fun z => (A.turn P (φ.symm z)).symm := funext fun z => (h5 z).2
      exact ⟨J, h1 ▸ ⟨φ.symm x, mem_univ _, φ.apply_symm_apply x⟩, .of_forall fun z => (h5 z).1, h3,
        h4⟩
  · rintro (i | i) x p q
    · exact hH.map_mul () x p q
    · exact (A.turn P (φ.symm x)).injective (by simp [hA.map_mul])
  · have hb (i : ι) (x : H.Space) : b i (a₁ x) ∈ (b i).target :=
      (b i).map_source (hY.source_eq i ▸ mem_univ _)
    have hab {i : ι} {x : H.Space} {y : N.Space} (h : b i (a₁ x) = a (φ.symm y)) : False :=
      hY.compl_range.ge (mem_iUnion.2 ⟨i, hb i x⟩) ⟨_, h.symm⟩
    rintro ⟨i | i, x⟩ ⟨k | k, y⟩ hxy
    · have hxy : b i (a₁ x) = b k (a₁ y) := hxy
      obtain rfl : i = k := by_contra fun hik =>
        disjoint_left.1 (hY.disjoint hik) (hb i x) (hxy ▸ hb k y)
      obtain ⟨⟩ := @hH.bijective.1 ⟨(), x⟩ ⟨(), y⟩
        ((b i).injOn (hY.source_eq i ▸ mem_univ _) (hY.source_eq i ▸ mem_univ _) hxy)
      rfl
    · exact (hab hxy).elim
    · exact (hab hxy.symm).elim
    · obtain rfl := φ.symm.injective (hw.isOpenEmbedding.injective hxy)
      rfl
  · intro y
    by_cases hy : y ∈ range a
    · obtain ⟨x, rfl⟩ := hy
      exact ⟨⟨.inr (), φ x⟩, congrArg a (φ.symm_apply_apply x)⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hY.compl_range.le hy)
      obtain ⟨⟨_, x⟩, hx⟩ := hH.bijective.2 ((b i).symm y)
      exact ⟨⟨.inl i, x⟩, (congrArg (b i) hx).trans ((b i).right_inv hi)⟩

/-- The coordinates of the copies of a three-torus. -/
def torusCopy (φ : K.Space ≃ₜ L.Space) (e : K.Space ≃ₜ FlatTorus 2 × Circle) (i : ι) (x : L.Space) :
    (Σ _ : ι, Circle × Circle) × Circle :=
  (⟨i, torusAngles (e (φ.symm x)).1⟩, (e (φ.symm x)).2)

/-- The isomorphisms of the fibres over a three-torus. -/
def torusCopyMark (φ : K.Space ≃ₜ L.Space) (e : K.Space ≃ₜ FlatTorus 2 × Circle) (x : L.Space) :
    ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (K.turn (fun y => torusLine (torusAngles (e y).1)) (φ.symm x)).symm

/-- **The products of the tori and the circle** are copies of one slice. -/
theorem IsHopfSum.isRing [OrbifoldSpace ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle)]
    {TS : MetricFrame ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle) 2} {G : QuaternionBundle TS}
    (hY : IsHopfSum F₀ A.marked.orientation P U F a b u) (hs : IsSharp (𝓡 3) Y)
    (hG : G.cylinder.AgreesAlong F.toMetricBundle (u true)) (hu : (u true).source = univ)
    (hU : ∀ i, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (U i))
    (ho : ∀ i, (Surface.torusOrientation.prod Manifold3.realLine).Preserves A.marked.orientation
      (U i)) (hP : ∀ i p, P (U i p) = torusLine p.1)
    {o : Manifold.Orientation (𝓡 2) (FlatTorus 2)} {q : FlatTorus 2 × ℝ → K.Space}
    (hq : Manifold3.IsMappingTorusMap o (Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞)
      K.marked.orientation q) (ho' : o.Preserves Surface.torusOrientation torusAngles)
    {e : K.Space ≃ₜ FlatTorus 2 × Circle}
    (he : ∀ s t, e (q (s, t)) = (s, Circle.exp (-(2 * Real.pi * t))))
    (hK : K.bundle.IsOfLine fun y => torusLine (torusAngles (e y).1)) {φ : K.Space ≃ₜ L.Space}
    {e' : L.Generator ≃ K.Generator} (hL : L.IsCopy K φ e') :
    Join.IsRing (fun _ : ι => L) G (torusCopy φ e) fun _ => torusCopyMark φ e := by
  obtain ⟨TZ, FZ, hTZ, hFZ, hw⟩ := hY.isWindow
  have hK' := K.isLineBy_turn hK
  refine ⟨fun i x => ?_, fun i x r s => (K.turn (fun y => torusLine (torusAngles (e y).1))
    (φ.symm x)).injective (by simp [torusCopyMark, hK'.map_mul]), ?_, ?_⟩
  · have : Nonempty K.Space := ⟨φ.symm x⟩
    let c (p : FlatTorus 2 × ℝ) : A.Space := U i (torusAngles p.1, p.2)
    have hc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c := fun p =>
      ((torusAngles.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).isLocalDiffeomorph p).comp _ _
        (hU i _)
    have hc' : (o.prod Manifold3.realLine).Preserves A.marked.orientation c := fun p =>
      (ho i _).comp ((ho' p.1).prodMap (Manifold.Orientation.preservesAt_id _ p.2)
        (torusAngles.mdifferentiable (by simp) _) mdifferentiableAt_id)
          ((hU i _).mdifferentiableAt (by simp))
          ((torusAngles.mdifferentiable (by simp) _).prodMap mdifferentiableAt_id)
    obtain ⟨p, hp⟩ := hq.surjective (φ.symm x)
    obtain ⟨Φ, hΦ, hqΦ⟩ := hq.isLocalDiffeomorph p
    obtain ⟨Ψ, hΨ, hcΨ⟩ := hc p
    let s := Φ.toOpenPartialHomeomorph
    have hs' (y) (hy : y ∈ s.target) : q (s.symm y) = y :=
      (hqΦ (s.map_target hy)).trans (s.right_inv hy)
    let j := s.symm.trans Ψ.toOpenPartialHomeomorph
    have hj' (y) (hy : y ∈ j.source) : j y = c (s.symm y) := (hcΨ hy.2).symm
    have hjs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ j j.source :=
      Ψ.contMDiffOn_toFun.comp' Φ.contMDiffOn_invFun
    have hj : K.frame.IsPositive TZ j := by
      refine K.isOriented.isPositive hTZ hjs (Φ.contMDiffOn_toFun.comp' Ψ.contMDiffOn_invFun)
        fun y hy => ?_
      have h1 : (o.prod Manifold3.realLine).PreservesAt A.marked.orientation (j ∘ q) (s.symm y) :=
        (hc' _).congr_of_eventuallyEq <| by
          filter_upwards [s.open_source.mem_nhds (s.map_target hy.1),
            Ψ.open_source.mem_nhds hy.2] with p hp hp'
          exact (hcΨ hp').trans (congrArg Ψ ((congrArg s.symm (hqΦ hp)).trans (s.left_inv hp))).symm
      have h2 := (hq.preserves (s.symm y)).of_comp_right h1 (by
        rw [hs' y hy.1]
        exact (hjs.contMDiffAt (j.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
          (hq.mdifferentiableAt _)
      rwa [hs' y hy.1] at h2
    obtain ⟨J, W, h1, h2, h3, -, h4⟩ := QuaternionBundle.exists_isCovered_of_isLineBy hL.isWindow hw
      (hL.regular_eq ▸ subset_univ _) (hw.mem_regular hs) hK' hFZ hj fun y hy => by
        rw [hj' y hy, hP, ← hs' y hy.1, he, hs' y hy.1]
    have hx : φ.symm x ∈ j.source := by
      rw [← hp, hqΦ hΦ]
      refine ⟨s.map_source hΦ, ?_⟩
      show s.symm (s p) ∈ Ψ.source
      rwa [s.left_inv hΦ]
    have hxj := (j.open_source.preimage φ.symm.continuous).mem_nhds hx
    have h5 (z : L.Space) (hz : φ.symm z ∈ j.source) :
        J z = u true ((s.symm (φ.symm z)).2, (torusCopy φ e i z).1) := by
      have h6 := (h2 _ hz).1
      rw [φ.apply_symm_apply, hj' _ hz] at h6
      rw [h6, torusCopy]
      nth_rw 3 [← hs' _ hz.1]
      rw [he, hY.apply_true]
    refine ⟨fun z => (s.symm (φ.symm z)).2, ?_, ?_⟩
    · filter_upwards [hxj] with z hz
      show (e (φ.symm z)).2 = _
      nth_rw 1 [← hs' _ hz.1]
      exact congrArg Prod.snd (he _ _)
    · have h6 (z) (hz : z ∈ J.source) : torusCopyMark φ e z = W z := by
        obtain ⟨y, hy, rfl⟩ := h1.le hz
        rw [(h2 y hy).2, torusCopyMark, φ.symm_apply_apply]
        rfl
      refine (MetricBundle.AgreesAt.comp_isCoveredAt (a := J) (w := x)
        (hG.symm.agreesAt (h5 x hx ▸ (u true).map_source (hu ▸ mem_univ _)))
          ⟨J, h1.ge ⟨_, hx, φ.apply_symm_apply x⟩, .rfl, h3, h4.congr h6⟩).congr ?_
      filter_upwards [hxj] with z hz
      exact ((congrArg _ (h5 z hz)).trans ((u true).left_inv (hu ▸ mem_univ _))).symm
  · rintro ⟨i, x⟩ ⟨k, y⟩ hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h1
    obtain rfl := φ.symm.injective (e.injective
      (Prod.ext (torusAngles.injective (eq_of_heq h3)) h2))
    rfl
  · rintro ⟨⟨i, z⟩, r⟩
    exact ⟨⟨i, φ (e.symm (torusAngles.symm z, r))⟩, by simp [torusCopy]⟩

end TightWeb

end FurtherProofs

end
