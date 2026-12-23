/-
Spherical classes of four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyModels
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologySweepDisc
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumMoves
import Canon.Lemmas.Manifold.DenseComplImage
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension

/-!
# Spherical classes

Classes of maps of the sphere form a subgroup of the second homology.  A map of the sphere into a
four-manifold is moved off any point without changing its class, so when all classes of two
summands are spherical, so are those of their sum; the converse holds by the collapses.

## Main definitions

* `HandleCalculus.Wall.HasSphericalClasses`: every second class is carried by a sphere.

## Main results

* `HandleCalculus.Wall.exists_sphereMap_avoiding`: a sphere is moved off a point.
* `HandleCalculus.Wall.HasSphericalClasses.sum`, `HandleCalculus.Wall.HasSphericalClasses.of_sum`:
  sums and summands.
* `HandleCalculus.Wall.hasSphericalClasses_projectivePlaneModel`: the planes.
-/

open Set Function Filter Topology Metric AlgebraicTopology SingularHomology Manifold
open BordismB (IsInteriorSum IsSumData)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Every second class of the manifold is the image of a class of the sphere under some map. -/
def HasSphericalClasses (W : ClosedFour) : Prop :=
  ∀ γ : H₂ S2, (∀ x, ∃ n : ℤ, x = n • γ) →
    ∀ y, ∃ g : C(S2, W.carrier), push₂ g γ = y

variable {W Z S : ClosedFour}

/-- The opposite of a spherical class is spherical. -/
theorem exists_sphereMap_neg [PathConnectedSpace W.carrier] (γ : H₂ S2) (g : C(S2, W.carrier)) :
    ∃ g', push₂ g' γ = -push₂ g γ := by
  let x := (PathConnectedSpace.nonempty (X := W.carrier)).some
  obtain ⟨e, he, hg⟩ := exists_glueCaps_const g x
  refine ⟨glueCaps e (ContinuousMap.const R2 x) fun v hv => (he v hv).symm,
    eq_neg_of_add_eq_zero_left ?_⟩
  rw [← hg, push₂_glueCaps_add (fun v hv => (he v hv).symm) he γ]
  exact push₂_glueCaps_self e γ

/-- A sum of spherical classes is spherical. -/
theorem exists_sphereMap_add [PathConnectedSpace W.carrier] (γ : H₂ S2)
    (g g' : C(S2, W.carrier)) : ∃ k, push₂ k γ = push₂ g γ + push₂ g' γ := by
  let x := (PathConnectedSpace.nonempty (X := W.carrier)).some
  obtain ⟨g₁, hg₁⟩ := exists_sphereMap_neg γ g
  obtain ⟨e₁, he₁, h₁⟩ := exists_glueCaps_const g₁ x
  obtain ⟨e, he, h⟩ := exists_glueCaps_const g' x
  have hback : push₂ (glueCaps e₁ (ContinuousMap.const R2 x) fun v hv => (he₁ v hv).symm) γ =
      push₂ g γ := by
    refine add_right_cancel (b := -push₂ g γ) ?_
    rw [add_neg_cancel, ← hg₁, ← h₁, push₂_glueCaps_add (fun v hv => (he₁ v hv).symm) he₁ γ]
    exact push₂_glueCaps_self e₁ γ
  exact ⟨glueCaps e₁ e fun v hv => (he₁ v hv).symm.trans (he v hv), by
    rw [← push₂_glueCaps_add (fun v hv => (he₁ v hv).symm) he γ, hback, h]⟩

/-- A multiple of a spherical class is spherical. -/
theorem exists_sphereMap_zsmul [PathConnectedSpace W.carrier] (γ : H₂ S2) (g : C(S2, W.carrier))
    (n : ℤ) : ∃ k, push₂ k γ = n • push₂ g γ := by
  induction n using Int.induction_on with
  | zero =>
    let c := ContinuousMap.const R2 (PathConnectedSpace.nonempty (X := W.carrier)).some
    exact ⟨glueCaps c c fun _ _ => rfl, (push₂_glueCaps_self c γ).trans (zero_zsmul _).symm⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', hk'⟩ := exists_sphereMap_add γ k g
    exact ⟨k', by rw [hk', hk, add_zsmul, one_zsmul]⟩
  | pred n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨g', hg'⟩ := exists_sphereMap_neg γ g
    obtain ⟨k', hk'⟩ := exists_sphereMap_add γ k g'
    exact ⟨k', by rw [hk', hk, hg', sub_zsmul, one_zsmul]⟩

/-- **A sphere is moved off a point** without changing its classes. -/
theorem exists_sphereMap_avoiding [ConnectedSpace W.carrier] (g : C(S2, W.carrier))
    {i : R4 → W.carrier} (hi : IsOpenEmbedding i) (p : W.carrier) :
    ∃ g' : C(S2, ↥({p}ᶜ : Set W.carrier)), push₂ ((inclCompl p).comp g') = push₂ g := by
  classical
  -- the map in the chart, smoothed
  let K : Set S2 := g ⁻¹' (i '' closedBall 0 3)
  have hK : IsClosed K :=
    ((((isCompact_closedBall 0 3).image hi.continuous).isClosed).preimage g.continuous)
  let u : C(K, R4) := ⟨fun s => hi.isEmbedding.toHomeomorph.symm
      ⟨g s, image_subset_range _ _ s.2⟩, hi.isEmbedding.toHomeomorph.symm.continuous.comp
      ((g.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hu : ∀ s : K, i (u s) = g s := fun s => congrArg Subtype.val
    (hi.isEmbedding.toHomeomorph.apply_symm_apply ⟨g s, image_subset_range _ _ s.2⟩)
  obtain ⟨f, hf⟩ := u.exists_restrict_eq hK
  have hfi : ∀ {s}, s ∈ K → i (f s) = g s := fun {s} hs => by
    rw [← hu ⟨s, hs⟩, ← hf]
    rfl
  obtain ⟨k, hk, -⟩ := f.continuous.exists_contMDiff_approx (𝓡 2) (⊤ : ℕ∞) continuous_const
    fun _ => one_pos
  have hd := Manifold.dense_compl_image_of_contMDiffOn (f := ⇑k) isOpen_univ
    (k.contMDiff.contMDiffOn.of_le (by simp)) (by simp)
  obtain ⟨q, hq, hqk⟩ := hd.exists_mem_open isOpen_ball ⟨(0 : R4), mem_ball_self one_pos⟩
  -- the smoothed map is taken near the centre only
  let χ : R4 → ℝ := fun v => max 0 (min 1 (3 - ‖v‖))
  have hχ : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1 := fun v =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let w : I × S2 → R4 := fun x => f x.2 + ((x.1 : ℝ) * χ (f x.2)) • (k x.2 - f x.2)
  have hw : Continuous w := by
    have := k.contMDiff.continuous
    unfold w χ
    fun_prop
  let H : C(I × S2, W.carrier) := ⟨fun x => if x.2 ∈ K then i (w x) else g x.2, by
    refine continuous_if (fun x hx => ?_) (hi.continuous.comp hw).continuousOn
      (g.continuous.comp continuous_snd).continuousOn
    have hxK : x.2 ∈ K :=
      (hK.preimage continuous_snd).frontier_subset hx
    have h3 : χ (f x.2) = 0 := by
      by_contra hne
      have hlt : ‖f x.2‖ < 3 := by
        by_contra h
        exact hne (max_eq_left ((min_le_right _ _).trans (by linarith)))
      refine hx.2 ((mem_interior_iff_mem_nhds).2 ?_)
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((g.continuous.isOpen_preimage _ (hi.isOpenMap _ isOpen_ball)).mem_nhds
          (show x.2 ∈ g ⁻¹' (i '' ball 0 3) from
            ⟨f x.2, mem_ball_zero_iff.2 hlt, hfi hxK⟩))] with y hy
      exact image_mono ball_subset_closedBall hy
    show i (w x) = g x.2
    simp only [w, h3, mul_zero, zero_smul, add_zero]
    exact hfi hxK⟩
  have hH0 : ∀ s, H (0, s) = g s := fun s => by
    show (if _ then _ else _) = _
    split_ifs with hs
    · simpa [w] using hfi hs
    · rfl
  have hH1 : ∀ s, H (1, s) ≠ i q := fun s => by
    show (if _ then _ else _) ≠ _
    split_ifs with hs
    · refine fun e => ?_
      have he : w (1, s) = q := hi.injective e
      have hq1 : ‖q‖ < 1 := mem_ball_zero_iff.1 hqk
      by_cases h2 : ‖f s‖ ≤ 2
      · have h1 : χ (f s) = 1 := by
          simp only [χ]
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        exact hq ⟨s, trivial, by simpa [w, h1] using he⟩
      · have hd1 : ‖k s - f s‖ < 1 := by simpa [dist_eq_norm] using hk s
        have hm : ‖χ (f s) • (k s - f s)‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg (hχ _).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ _).2).trans_lt hd1
        have hn := norm_sub_norm_le (f s) (-(χ (f s) • (k s - f s)))
        rw [norm_neg, sub_neg_eq_add] at hn
        simp [w] at he
        rw [he] at hn
        linarith [not_le.1 h2]
    · exact fun e => hs ⟨q, closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 3)
        (ball_subset_closedBall hqk), e.symm⟩
  obtain ⟨τ, -, hτ, hτi⟩ := exists_movePoint (i q) p
  let g₁ : C(S2, W.carrier) := H.comp ⟨fun s => (1, s), by fun_prop⟩
  refine ⟨⟨fun s => ⟨τ (g₁ s), fun e => hH1 s (τ.injective ((mem_singleton_iff.1 e).trans
    hτ.symm))⟩, (τ.continuous.comp g₁.continuous).subtype_mk _⟩, push₂_congr ?_⟩
  have h01 : ContinuousMap.Homotopic g g₁ := ⟨⟨H, hH0, fun _ => rfl⟩⟩
  exact (ContinuousMap.Homotopic.comp hτi h01.symm)

/-- A manifold whose spheres generate has all classes spherical in the sum with another. -/
theorem HasSphericalClasses.sum [SimplyConnectedSpace Z.carrier] [SimplyConnectedSpace S.carrier]
    (hZ : HasSphericalClasses Z) (hS : HasSphericalClasses S) (hs : IsInteriorSum S Z W) :
    HasSphericalClasses W := by
  have := simplyConnectedSpace_interiorSum hs
  intro γ hγ y
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  have hn := isNeck_of_sumData hd
  obtain ⟨u, v, rfl⟩ := hn.exists_add y
  obtain ⟨g₁, hg₁⟩ := hZ γ hγ (push₂ (inclCompl (i₁ 0)) u)
  obtain ⟨g₂, hg₂⟩ := hS γ hγ (push₂ (inclCompl (i₂ 0)) v)
  obtain ⟨g₁', hg₁'⟩ := exists_sphereMap_avoiding g₁ hn.left (i₁ 0)
  obtain ⟨g₂', hg₂'⟩ := exists_sphereMap_avoiding g₂ hn.right (i₂ 0)
  rw [← hg₁', ← push₂_comp] at hg₁
  rw [← hg₂', ← push₂_comp] at hg₂
  obtain ⟨k, hk⟩ := exists_sphereMap_add γ (hn.glueLeft.comp g₁') (hn.symm.glueLeft.comp g₂')
  refine ⟨k, hk.trans ?_⟩
  rw [← push₂_comp, ← push₂_comp, (bijective_push₂_compl hn.left).1 hg₁,
    (bijective_push₂_compl hn.right).1 hg₂]

/-- A summand of a manifold with spherical classes has spherical classes. -/
theorem HasSphericalClasses.of_sum (hW : HasSphericalClasses W) (hs : IsInteriorSum S Z W) :
    HasSphericalClasses Z ∧ HasSphericalClasses S := by
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  obtain ⟨c₁, c₂, hb, -⟩ := (isNeck_of_sumData hd).exists_sumCollapses
  refine ⟨fun γ hγ y => ?_, fun γ hγ y => ?_⟩
  · obtain ⟨x, hx⟩ := hb.2 (y, 0)
    obtain ⟨g, rfl⟩ := hW γ hγ x
    exact ⟨c₁.comp g, (push₂_comp _ _ γ).symm.trans (congrArg Prod.fst hx)⟩
  · obtain ⟨x, hx⟩ := hb.2 (0, y)
    obtain ⟨g, rfl⟩ := hW γ hγ x
    exact ⟨c₂.comp g, (push₂_comp _ _ γ).symm.trans (congrArg Prod.snd hx)⟩

/-- Spherical classes are carried by homeomorphisms. -/
theorem HasSphericalClasses.of_homeomorph (hW : HasSphericalClasses W)
    (φ : W.carrier ≃ₜ Z.carrier) : HasSphericalClasses Z := fun γ hγ y => by
  obtain ⟨g, hg⟩ := hW γ hγ (push₂ (φ.symm : C(Z.carrier, W.carrier)) y)
  refine ⟨(φ : C(W.carrier, Z.carrier)).comp g, ?_⟩
  rw [← push₂_comp, hg, push₂_comp, show (φ : C(W.carrier, Z.carrier)).comp
    (φ.symm : C(Z.carrier, W.carrier)) = ContinuousMap.id _ from
      ContinuousMap.ext fun z => φ.apply_symm_apply z, push₂_id]

/-- Spherical classes are carried by equivalences. -/
theorem HasSphericalClasses.equiv (hW : HasSphericalClasses W) (e : W.Equiv Z) :
    HasSphericalClasses Z :=
  let ⟨ψ, _⟩ := e
  hW.of_homeomorph ψ.toHomeomorph

/-- The classes of the plane are spherical: they are carried by the line at infinity. -/
theorem hasSphericalClasses_projectivePlaneModel
    (o : Manifold.Orientation (𝓡 4) Kirby.ProjectivePlane) :
    HasSphericalClasses (BordismB.projectivePlaneModel o) := by
  intro γ hγ y
  have := simplyConnectedSpace_projectivePlaneModel o
  let φ := (BordismB.projectivePlaneModelDiffeo o).toHomeomorph
  let inc := inclCompl (X := Kirby.ProjectivePlane) Kirby.ProjectivePlane.origin
  obtain ⟨v, hv⟩ : ∃ v : H₂ ↥({Kirby.ProjectivePlane.origin}ᶜ : Set Kirby.ProjectivePlane),
      push₂ inc v = push₂ (φ : C(_, _)) y :=
    (bijective_push₂_compl (Kirby.ProjectivePlane.isOpenEmbedding_chartInv 2)).2 _
  let l : C(S2, (BordismB.projectivePlaneModel o).carrier) :=
    (φ.symm : C(_, _)).comp (inc.comp Kirby.ProjectivePlane.infinityLine)
  have hφ : (φ.symm : C(Kirby.ProjectivePlane, (BordismB.projectivePlaneModel o).carrier)).comp
      (φ : C((BordismB.projectivePlaneModel o).carrier, Kirby.ProjectivePlane)) =
        ContinuousMap.id _ := ContinuousMap.ext fun z => φ.symm_apply_apply z
  have hy : y = push₂ l (push₂ Kirby.ProjectivePlane.sphereProj v) := by
    rw [← push₂_comp, ← push₂_comp, push₂_comp Kirby.ProjectivePlane.infinityLine,
      push₂_congr Kirby.ProjectivePlane.homotopic_infinityLine_sphereProj, push₂_id, hv,
      push₂_comp, hφ, push₂_id]
  obtain ⟨n, hn⟩ := hγ (push₂ Kirby.ProjectivePlane.sphereProj v)
  rw [hn, map_zsmul] at hy
  rw [hy]
  exact exists_sphereMap_zsmul γ l n

end HandleCalculus.Wall
