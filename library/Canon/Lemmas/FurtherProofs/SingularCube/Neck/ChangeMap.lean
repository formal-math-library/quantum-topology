/-
Isomorphisms between the changes of a crossing in two hosts.
-/
import Canon.Lemmas.Manifold.EquationPull
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.OrientedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameMatrix
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.HostMap

/-!
# Changes in two hosts

Two hosts which are isomorphic over the place of the changes of a crossing have the same changes
there.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsFormMapAt.comp`: identifications do not change the action
  of a map on functions and forms.
* `FurtherProofs.SingularCube.IsPlaceMap.exists_isCovered`: the isomorphism of the changes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (polarTurn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace I₁ Y]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {Y' : Type*}
  [TopologicalSpace Y'] [OrbifoldSpace I₂ Y'] {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4}
  {S : MetricFrame I₁ Y 4} {S' : MetricFrame I₂ Y' 4}

/-- Identifications do not change the action of a map on functions and forms. -/
theorem MetricFrame.IsFormMapAt.comp {j : OpenPartialHomeomorph X' X} {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {φ : OpenPartialHomeomorph Y' X'} {ψ : OpenPartialHomeomorph X Y} {y : Y'}
    (hφ : S'.IsIdentification T' φ) (hψ : T.IsIdentification S ψ)
    (h : T'.IsFormMapAt T j (φ y) U) (hy : y ∈ φ.source) (hy' : j (φ y) ∈ ψ.source) :
    S'.IsFormMapAt S (φ.trans (j.trans ψ)) y U := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨a, ha⟩ := hφ y hy
  obtain ⟨b, hb⟩ := hψ _ hy'
  refine ⟨_, ha.toIsLift.trans (he.trans hb.toIsLift), congrArg polarTurn ?_⟩
  have h1 := (he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp)
  have h2 := (hb.contMDiffAt hb.lift_mem_source).mdifferentiableAt (by simp)
  rw [← he.apply_lift] at h2
  have h3 := InstantonKnot.MetricFrame.derivMatrix_comp (T := S.cover) (T' := T.cover)
    (T'' := T'.cover) h2 h1
  have h4 := h2.comp _ h1
  rw [he.apply_lift, hb.derivMatrix_eq_one, mul_one] at h3
  rw [← ha.apply_lift] at h3 h4
  have h5 := InstantonKnot.MetricFrame.derivMatrix_comp (T := S.cover) (T' := T'.cover)
    (T'' := S'.cover) h4 ((ha.contMDiffAt ha.lift_mem_source).mdifferentiableAt (by simp))
  rw [ha.derivMatrix_eq_one, one_mul, h3, ha.apply_lift] at h5
  exact h5.symm

end FurtherProofs.Orbifold

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace
open InstantonKnot (polarTurn polarTurn_mul)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [SigmaCompactSpace Y']
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace (𝓡 3) X'] {T' : MetricFrame (𝓡 3) X' 3}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {S' : InstantonKnot.MetricFrame (𝓡 3) Y' 3}
  {C : ConeStructure (𝓡 3) Y} {C' : ConeStructure (𝓡 3) Y'} {q : X ≃ₜ Y} {q' : X' ≃ₜ Y'}
  {ε m a b : ℝ} {Ψ : Circle × ℂ → Y} {Ψ' : Circle × ℂ → Y'}

variable {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {D' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y')}
  {R' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D') 4}
  {G : QuaternionBundle R} {G' : QuaternionBundle R'}

/-- The map between two changes in the ball. -/
private theorem isPositive_ball (hε : 0 < ε) (h : IsHost F S C q ε m Ψ)
    (hR : R.IsPositiveOver S.cylinder) (hR' : R'.IsPositiveOver S'.cylinder)
    {Z : Set (ℝ × (Circle × ℂ))}
    (hD : ∀ t ∈ Ioo (a - 4) (b + 4), ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ≤ m →
      (t, tonguePoint ε p) ∉ Z → ∀ k l,
      (t, Ψ (tonguePoint ε p)) ∈ D.source k → (t, Ψ' (tonguePoint ε p)) ∈ D'.source l →
        IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
          (fun x => D.equation k (x.1, Ψ (tonguePoint ε x.2)))
          (fun x => D'.equation l (x.1, Ψ' (tonguePoint ε x.2))) (t, p))
    {ψ : OpenPartialHomeomorph Y Y'} {hB : IsOpen ((fun p => Ψ (tonguePoint ε p)) '' ball 0 m)}
    (hψ : ∀ x, ψ (Ψ x) = Ψ' x) (hS : S.IsPositive S' (ψ.restrOpen _ hB))
    (hW : IsOpen (Prod.map id Ψ '' Zᶜ : Set (ℝ × Y))) :
    R.IsPositive R' (show OpenPartialHomeomorph (ConeManifold D) (ConeManifold D') from
      ((OpenPartialHomeomorph.ofSet (Ioo (a - 4) (b + 4)) isOpen_Ioo).prod
        (ψ.restrOpen _ hB)).restrOpen _ hW) := by
  have h1 := (hS.prod (φ := .ofSet (Ioo (a - 4) (b + 4)) isOpen_Ioo) contDiffOn_id contDiffOn_id
    fun t _ => by
      show 0 < deriv id t
      simp).restrOpen hW
  refine hR.isPositive hR' h1 ?_
  rintro ⟨t, y⟩ hx
  obtain ⟨k, hk⟩ := D.exists_mem_source (t, y)
  obtain ⟨l, hl⟩ := D'.exists_mem_source (t, ψ y)
  refine ConeManifold.isLocalDiffeomorphAt ⟨⟨_, OpenPartialHomeomorph.open_source _,
    OpenPartialHomeomorph.open_target _, h1.contMDiffOn, h1.contMDiffOn_symm⟩, hx, fun _ _ => rfl⟩
      hk hl ?_
  obtain ⟨⟨ht, -, p, hp, rfl⟩, ⟨t', x⟩, hxZ, h2⟩ := hx
  obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
  obtain rfl := h.injective h3
  have hβ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id fun p => Ψ (tonguePoint ε p)) (t', p) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t')
      (h.isLocalDiffeomorph_tongue hε.ne' p)
  refine IsConformalAt.of_comp (φ := Prod.map id fun p => Ψ (tonguePoint ε p)) (x := (t', p)) ?_ hβ
  refine (hD t' ht p (mem_ball_zero_iff.1 hp).le hxZ k l hk (hψ _ ▸ hl)).symm.congr ?_ .rfl
  exact .of_forall fun x => congrArg (fun y => D'.equation l (x.1, y)) (hψ _)

/-- **Changes in two hosts are the same over the place** if the slices are the same there off the
unit ball and the changes are the same in the larger ball.  The latter may be true only off the
closed set `Z`.  On the set `A` the isomorphism is the given one of the slices. -/
theorem IsHostChange.exists_isCovered (hε : 0 < ε) (hm : 1 < m) (h : IsHost F S C q ε m Ψ)
    (h' : IsHost F' S' C' q' ε m Ψ') (hG : IsHostChange F G S q ε m Ψ a b)
    (hG' : IsHostChange F' G' S' q' ε m Ψ' a b) {e : OpenPartialHomeomorph X X'}
    (he : T.IsPositive T' e) {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hF : F.IsCovered F'.toMetricBundle e V)
    (heq : ∀ x ∈ e.source, ∃ y, Ψ y = q x ∧ Ψ' y = q' (e x))
    (hes : ∀ x ∈ place ε m, x ∉ tonguePoint ε '' closedBall 0 1 → q.symm (Ψ x) ∈ e.source)
    (hf : ∀ (t : ℝ) (p), ‖p‖ ≤ m → q.symm (Ψ (tonguePoint ε p)) ∈ e.source →
      T.cylinder.IsFormMapAt T'.cylinder ((OpenPartialHomeomorph.refl ℝ).prod e)
        (t, q.symm (Ψ (tonguePoint ε p))) (V (q.symm (Ψ (tonguePoint ε p)))))
    {Z : Set (ℝ × (Circle × ℂ))} (hZ : IsClosed Z)
    (hD : ∀ t ∈ Ioo (a - 4) (b + 4), ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ≤ m →
      (t, tonguePoint ε p) ∉ Z → ∀ k l,
      (t, Ψ (tonguePoint ε p)) ∈ D.source k → (t, Ψ' (tonguePoint ε p)) ∈ D'.source l →
        IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
          (fun x => D.equation k (x.1, Ψ (tonguePoint ε x.2)))
          (fun x => D'.equation l (x.1, Ψ' (tonguePoint ε x.2))) (t, p)) :
    ∃ (j : OpenPartialHomeomorph (ConeManifold D) (ConeManifold D'))
      (U : ConeManifold D → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (A : Set (ConeManifold D)), R.IsPositive R' j ∧
        (∀ x p q, U x (p * q) = U x p * U x q) ∧ G.IsCovered G'.toMetricBundle j U ∧ IsOpen A ∧
        (∀ p ∈ j.source, ∃ x, Ψ x = p.2 ∧ j p = (p.1, Ψ' x)) ∧
        (∀ p ∈ A, p ∈ j.source ∧ U p = V (q.symm p.2)) ∧
        ∀ t ∈ Ioo (a - 4) (b + 4), ∀ x ∈ place ε m, (t, x) ∉ Z → (t, Ψ x) ∈ j.source ∧
          (q.symm (Ψ x) ∈ e.source → (t ∈ Icc a b → x ∉ tonguePoint ε '' closedBall 0 1) →
            (t, Ψ x) ∈ A) := by
  classical
  obtain ⟨ψ, hψs, hψ, hS⟩ := h.exists_isPositive h'
  have hB := (h.isLocalDiffeomorph_tongue hε.ne').isOpenMap _ (isOpen_ball (x := 0) (ε := m))
  have hW : IsOpen (Prod.map id Ψ '' Zᶜ : Set (ℝ × Y)) :=
    (IsOpenMap.id.prodMap h.isLocalDiffeomorph.isOpenMap) _ hZ.isOpen_compl
  have h2 := isPositive_ball hε h hG.isPositiveOver hG'.isPositiveOver hD hψ (hS.restrOpen hB) hW
  obtain ⟨i, hi, hi', hiR, hiG⟩ := hG.exists_isIdentification
  obtain ⟨i', hj, hj', hjR, hjG⟩ := hG'.exists_isIdentification
  obtain ⟨O, hO, hOB, hOG⟩ := hG.exists_agreesAlong
  obtain ⟨O', hO', hOB', hOG'⟩ := hG'.exists_agreesAlong
  let J : OpenPartialHomeomorph (ConeManifold D) (ConeManifold D') :=
    (show OpenPartialHomeomorph (ℝ × Y) (ℝ × Y') from (OpenPartialHomeomorph.refl ℝ).prod ψ)
  let j₁ : OpenPartialHomeomorph (ConeManifold D) (ConeManifold D') :=
    i.symm.trans (((OpenPartialHomeomorph.refl ℝ).prod e).trans i')
  let j₂ : OpenPartialHomeomorph (ConeManifold D) (ConeManifold D') :=
    (show OpenPartialHomeomorph (ℝ × Y) (ℝ × Y') from
      ((OpenPartialHomeomorph.ofSet (Ioo (a - 4) (b + 4)) isOpen_Ioo).prod
        (ψ.restrOpen _ hB)).restrOpen _ hW)
  have hix {x : ConeManifold D} (hx : x ∈ i.target) : i.symm x = (x.1, q.symm x.2) := by
    have h3 := hi _ (i.map_target hx)
    rw [i.right_inv hx] at h3
    exact Prod.ext (congrArg Prod.fst h3).symm
      ((q.symm_apply_eq.2 (congrArg Prod.snd h3)).symm)
  have h1s {x : ConeManifold D} (hx : x ∈ j₁.source) : x ∈ J.source ∧ j₁ x = J x := by
    obtain ⟨h3, h4, h5⟩ := hx
    have h6 : j₁ x = i' (x.1, e (q.symm x.2)) :=
      congrArg (fun p : ℝ × X => i' (p.1, e p.2)) (hix h3)
    have h5 : (x.1, e (q.symm x.2)) ∈ i'.source :=
      (congrArg (fun p : ℝ × X => (p.1, e p.2) ∈ i'.source) (hix h3)).mp h5
    obtain ⟨w, hw, hw'⟩ := heq _
      ((congrArg (fun p : ℝ × X => p.2 ∈ e.source) (hix h3)).mp h4.2)
    rw [q.apply_symm_apply] at hw
    refine ⟨⟨mem_univ _, hψs ▸ ⟨w, hw⟩⟩, h6.trans ((hj _ h5).trans (Prod.ext rfl ?_))⟩
    show q' (e (q.symm x.2)) = ψ x.2
    rw [← hw', ← hw, hψ]
  have hs : IsOpen (j₁.source ∪ j₂.source) := j₁.open_source.union j₂.open_source
  let j := J.restrOpen _ hs
  have hj₁ {x : ConeManifold D} (hx : x ∈ j₁.source) : x ∈ j.source ∧ j₁ x = j x :=
    ⟨⟨(h1s hx).1, .inl hx⟩, (h1s hx).2⟩
  have hj₁' {x : ConeManifold D} (hx : x ∈ j₁.source) : j₁ =ᶠ[𝓝 x] j := by
    filter_upwards [j₁.open_source.mem_nhds hx] with y hy using (hj₁ hy).2
  have hj₂ {x : ConeManifold D} (hx : x ∈ j₂.source) : x ∈ j.source :=
    ⟨⟨mem_univ _, hx.1.2.1⟩, .inr hx⟩
  have hP₁ : R.IsPositive R' j₁ := hiG.isPositive.symm.trans
    ((he.prod contDiffOn_id contDiffOn_id fun t _ => by
      show 0 < deriv id t
      simp).trans hjG.isPositive)
  have hP : R.IsPositive R' j := .of_forall fun x hx => hx.2.elim
    (fun hx => ⟨j₁, hx, hj₁' hx, hP₁⟩) fun hx => ⟨j₂, hx, .rfl, h2⟩
  have hB' (x : ConeManifold D) : ∃ B, x ∈ j.source → (∃ d, OrbifoldSpace.IsLift j x d ∧
      R.cover.derivMatrix R'.cover d (lift x) = B) ∧
        (x ∈ j₁.source → x ∈ j₂.source → polarTurn B = V (q.symm x.2)) := by
    by_cases hx : x ∈ j₁.source ∧ x ∈ j₂.source
    · obtain ⟨p, hp, hpx⟩ := hx.2.1.2.2
      have h3 := hf x.1 p (mem_ball_zero_iff.1 hp).le
      rw [show Ψ (tonguePoint ε p) = x.2 from hpx] at h3
      replace h3 := h3 ((congrArg (fun p : ℝ × X => p.2 ∈ e.source) (hix hx.1.1)).mp hx.1.2.1.2)
      rw [← hix hx.1.1] at h3
      obtain ⟨d, hd, hdV⟩ := h3.comp hiR.symm hjR hx.1.1 hx.1.2.2
      exact ⟨_, fun _ => ⟨⟨d, hd.of_eqOn (fun y hy => (hj₁ hy).1) fun y hy => (hj₁ hy).2, rfl⟩,
        fun _ _ => hdV.symm⟩⟩
    · by_cases hxj : x ∈ j.source
      · obtain ⟨d, hd, -⟩ := hP x hxj
        exact ⟨_, fun _ => ⟨⟨d, hd, rfl⟩, fun h h' => (hx ⟨h, h'⟩).elim⟩⟩
      · exact ⟨1, fun h => (hxj h).elim⟩
  choose B hB' using hB'
  have hU := hP.isCovered_polarTurn fun x hx => (hB' x hx).1
  refine ⟨j, fun x => if x ∈ j₁.source then V (q.symm x.2) else polarTurn (B x), j₁.source, hP,
    fun x p q => ?_, ?_, j₁.open_source, fun x hx => ?_, fun x hx => ⟨(hj₁ hx).1, if_pos hx⟩,
    fun t ht x hx hxZ => ?_⟩
  · dsimp only
    split_ifs
    exacts [hV _ _ _, polarTurn_mul _ _ _]
  · refine .of_forall fun x hx => hx.2.elim (fun hx => ⟨fun x => V (q.symm x.2), ?_, j₁, hx,
      hj₁' hx, ?_⟩) fun hx => ⟨fun x => polarTurn (B x), ?_, _, ?_, ?_,
        hOG.isCovered.symm.trans (hU.trans hOG'.isCovered)⟩
    · filter_upwards [j₁.open_source.mem_nhds hx] with y hy using (if_pos hy).symm
    · refine (hiG.isCovered.symm.trans ((hF.prod contDiffOn_id contDiffOn_id).trans
        hjG.isCovered)).congr fun y hy => ?_
      exact congrArg (fun p : ℝ × X => V p.2) (hix hy.1).symm
    · filter_upwards [j₂.open_source.mem_nhds hx] with y hy
      split_ifs with hy'
      exacts [(hB' y (hj₂ hy)).2 hy' hy, rfl]
    · obtain ⟨ht, hx', p, hp, hpx⟩ := hx.1
      have hp' := (mem_ball_zero_iff.1 hp).le
      refine ⟨?_, hj₂ hx, ?_⟩
      · have h3 := hOB x.1 ht p hp'
        rwa [show Ψ (tonguePoint ε p) = x.2 from hpx] at h3
      · have h3 := hOB' x.1 ht p hp'
        rwa [← hψ, show Ψ (tonguePoint ε p) = x.2 from hpx] at h3
    · exact .rfl
  · obtain ⟨w, hw⟩ := hψs ▸ hx.1.2
    exact ⟨w, hw, Prod.ext rfl ((congrArg ψ hw).symm.trans (hψ w))⟩
  · by_cases h3 : q.symm (Ψ x) ∈ e.source ∧ (t ∈ Icc a b → x ∉ tonguePoint ε '' closedBall 0 1)
    · obtain ⟨w, hw, hw'⟩ := heq _ h3.1
      rw [q.apply_symm_apply] at hw
      obtain rfl := h.injective hw
      have h4 : i (t, q.symm (Ψ w)) = (t, Ψ w) :=
        (hi _ (hi' t ht w hx h3.2)).trans (Prod.ext rfl (q.apply_symm_apply _))
      have h5 : (t, Ψ w) ∈ i.target := h4 ▸ i.map_source (hi' t ht w hx h3.2)
      have h6 := hj' t ht w hx h3.2
      rw [hw', q'.symm_apply_apply] at h6
      have hx₁ : (t, Ψ w) ∈ j₁.source := ⟨h5, ⟨mem_univ _,
        (congrArg (fun p : ℝ × X => p.2 ∈ e.source) (hix h5)).mpr h3.1⟩,
          (congrArg (fun p : ℝ × X => (p.1, e p.2) ∈ i'.source) (hix h5)).mpr h6⟩
      exact ⟨(hj₁ hx₁).1, fun _ _ => hx₁⟩
    · have h4 : x ∈ tonguePoint ε '' closedBall 0 1 := by
        by_contra h4
        exact h3 ⟨hes x hx h4, fun _ => h4⟩
      obtain ⟨p, hp, rfl⟩ := h4
      have hx₂ : (t, Ψ (tonguePoint ε p)) ∈ j₂.source := ⟨⟨ht, hψs ▸ mem_range_self _, p,
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp).trans_lt hm), rfl⟩, _, hxZ, rfl⟩
      exact ⟨hj₂ hx₂, fun h4 h5 => (h3 ⟨h4, h5⟩).elim⟩

/-- **Changes in two hosts are the same over the place** if they are the same in the ball.  Both may
be true only off the closed set `Z`.  On the set `A`, off the changes, the isomorphism is the given
one of the hosts. -/
theorem IsPlaceMap.exists_isCovered {e : OpenPartialHomeomorph X X'} {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hε : 0 < ε) (hm : 1 < m) (hV : IsPlaceMap F F' q q' ε m Ψ Ψ' e V) (h : IsHost F S C q ε m Ψ)
    (h' : IsHost F' S' C' q' ε m Ψ') (hG : IsHostChange F G S q ε m Ψ a b)
    (hG' : IsHostChange F' G' S' q' ε m Ψ' a b) {Z : Set (ℝ × (Circle × ℂ))} (hZ : IsClosed Z)
    (hD : ∀ t ∈ Ioo (a - 4) (b + 4), ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ≤ m →
      (t, tonguePoint ε p) ∉ Z → ∀ k l,
      (t, Ψ (tonguePoint ε p)) ∈ D.source k → (t, Ψ' (tonguePoint ε p)) ∈ D'.source l →
        IsConformalAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
          (fun x => D.equation k (x.1, Ψ (tonguePoint ε x.2)))
          (fun x => D'.equation l (x.1, Ψ' (tonguePoint ε x.2))) (t, p)) :
    ∃ (j : OpenPartialHomeomorph (ConeManifold D) (ConeManifold D'))
      (U : ConeManifold D → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (A : Set (ConeManifold D)), R.IsPositive R' j ∧
        (∀ x p q, U x (p * q) = U x p * U x q) ∧ G.IsCovered G'.toMetricBundle j U ∧ IsOpen A ∧
        (∀ p ∈ j.source, ∃ x, Ψ x = p.2 ∧ j p = (p.1, Ψ' x)) ∧
        (∀ p ∈ A, p ∈ j.source ∧ U p = V (q.symm p.2)) ∧
        ∀ t ∈ Ioo (a - 4) (b + 4), ∀ x ∈ place ε m, (t, x) ∉ Z → (t, Ψ x) ∈ j.source ∧
          ((t ∈ Icc a b → x ∉ tonguePoint ε '' closedBall 0 1) → (t, Ψ x) ∈ A) := by
  obtain ⟨j, U, A, hj, hU, hjc, hA, hjs, hAV, h1⟩ := hG.exists_isCovered hε hm h h' hG'
    hV.isPositive hV.map_mul hV.isCovered (fun _ => hV.exists_eq) (fun _ hx _ => hV.mem_source hx)
    (fun t _ hp _ => hV.isFormMapAt t hp) hZ hD
  exact ⟨j, U, A, hj, hU, hjc, hA, hjs, hAV, fun t ht x hx hxZ =>
    (h1 t ht x hx hxZ).imp_right fun h => h (hV.mem_source hx)⟩

end FurtherProofs.SingularCube
