/-
A ball of a four-manifold that contains two given germs and runs along a given path.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Avoid
import Canon.Lemmas.FloerAnalysis.ISO.PathDrag
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.ClosedBordisms

/-!
# A ball along a path

In a connected manifold of dimension at least three let `σ` be a path between different points.
There is a ball in which the ends of `σ` lie, and every path of the ball between them is homotopic
to `σ`.  The ball is found by dragging one end of a small ball about the other end.  By the disc
theorem the ball can be chosen such that two given germs at the ends are two given germs in it.

## Main results

* `FurtherTheorems.StableTheory.exists_ball_path`: a ball along a path.
* `FurtherTheorems.StableTheory.exists_ball_germs`: the same with two germs.
* `FurtherTheorems.StableTheory.exists_ball_germs_closedFour`: the case of closed bordisms of
  dimension four.
-/

open Set Function Filter Module Topology
open scoped Manifold ContDiff
open HandleCalculus.Wall (ClosedFour)

noncomputable section

namespace FurtherTheorems.StableTheory

/-- The images of two paths of a simply connected space are homotopic. -/
theorem homotopic_of_eq_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {K : X → Y} (hK : Continuous K) {x y : X} (α β : Path x y) {p r : Y}
    {α' β' : Path p r} (hα : ∀ t, α' t = K (α t)) (hβ : ∀ t, β' t = K (β t)) :
    α'.Homotopic β' := by
  obtain rfl : p = K x := by simpa using hα 0
  obtain rfl : r = K y := by simpa using hα 1
  have h1 : α' = α.map hK := Path.ext (funext hα)
  have h2 : β' = β.map hK := Path.ext (funext hβ)
  rw [h1, h2]
  exact (SimplyConnectedSpace.paths_homotopic α β).map ⟨K, hK⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {p r : M}

/-- **A ball along a path** between different points, in dimension at least three. -/
theorem exists_ball_path (hE : 2 < finrank ℝ E) (hpr : p ≠ r) (σ : Path p r) :
    ∃ (j : E → M) (a b : E), IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j ∧ Injective j ∧ j a = p ∧
      j b = r ∧ ∀ (w : Path a b) (τ : Path p r), (∀ t, τ t = j (w t)) → τ.Homotopic σ := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by lia)
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨q, hq, hqi, rfl⟩ := Manifold.exists_ballChart (E := E) p
  have hqc : Continuous q := hq.contMDiff.continuous
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let l : Path (0 : E) u := ⟨⟨fun t => (t : ℝ) • u, by fun_prop⟩, by simp, by simp⟩
  let ρ : Path (q 0) (q u) := l.map hqc
  obtain ⟨γ, hγ, hh⟩ := DiscEmbedding.exists_homotopic_compl_finite (J := 𝓘(ℝ, E)) hE
    (isOpen_univ (X := M)) isPathConnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton (q 0))
    (a := ⟨q u, mem_univ _⟩) (b := ⟨r, mem_univ _⟩) (fun h => hu (hqi h)) (fun h => hpr h.symm)
    ((ρ.symm.trans σ).map (continuous_id.subtype_mk mem_univ))
  have hκ : (γ.map continuous_subtype_val).Homotopic (ρ.symm.trans σ) :=
    hh.map ⟨_, continuous_subtype_val⟩
  obtain ⟨F⟩ := FloerAnalysis.Isotopy.exists_drag (I := 𝓘(ℝ, E))
    (isOpen_compl_singleton (x := q 0)) (γ.map continuous_subtype_val) fun t => hγ t
  have hF0 : ∀ t, F.map t (q 0) = q 0 := fun t => F.map_of_notMem t _ (by simp)
  refine ⟨F.map 1 ∘ q, 0, u, fun z => IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) M (hq z)
    ((F.map 1).isLocalDiffeomorph _), (F.map 1).injective.comp hqi, hF0 1, F.map_one,
    fun w τ hτ => ?_⟩
  let I₁ : Path (0 : ℝ) 1 := ⟨⟨fun t => (t : ℝ), by fun_prop⟩, by simp, by simp⟩
  have key : ((Path.refl (q 0)).trans τ).Homotopic (ρ.trans F.track) := by
    refine homotopic_of_eq_comp (K := fun z : ℝ × E => F.map z.1 (q z.2))
      (F.contMDiff_map.continuous.comp (continuous_fst.prodMk (hqc.comp continuous_snd)))
      ((I₁.prod (Path.refl 0)).trans ((Path.refl 1).prod w))
      (((Path.refl 0).prod l).trans (I₁.prod (Path.refl u))) (fun t => ?_) fun t => ?_
    · simp only [Path.trans_apply]
      split_ifs
      · exact (hF0 _).symm
      · exact hτ _
    · simp only [Path.trans_apply]
      split_ifs
      · exact (F.map_zero _).symm
      · exact F.track_eq _
  have h1 : τ.Homotopic ((Path.refl (q 0)).trans τ) := ⟨(Path.Homotopy.reflTrans τ).symm⟩
  refine (h1.trans key).trans (((Path.Homotopic.refl ρ).hcomp (F.homotopic.trans hκ)).trans ?_)
  exact ⟨((Path.Homotopy.transAssoc _ _ _).symm.trans
    ((Path.Homotopy.reflTransSymm ρ).symm.hcomp (Path.Homotopy.refl σ))).trans
      (Path.Homotopy.reflTrans σ)⟩

/-- A ball along a path that preserves given orientations. -/
theorem exists_ball_path_preserves (hE : 2 < finrank ℝ E) (hpr : p ≠ r) (σ : Path p r)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (oM : Manifold.Orientation 𝓘(ℝ, E) M) :
    ∃ (j : E → M) (a b : E), IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j ∧ Injective j ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) o).Preserves oM j ∧ j a = p ∧ j b = r ∧
      ∀ (w : Path a b) (τ : Path p r), (∀ t, τ t = j (w t)) → τ.Homotopic σ := by
  obtain ⟨j, a, b, hj, hji, ha, hb, hσ⟩ := exists_ball_path hE hpr σ
  obtain ⟨c, hc⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) hj oM
  obtain ⟨L, rfl⟩ := Manifold.Orientation.exists_linearEquiv_map_eq (by lia) o c
  let L' : E ≃L[ℝ] E := L.toContinuousLinearEquiv
  have hL : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ L' := L'.toDiffeomorph.isLocalDiffeomorph
  refine ⟨j ∘ L', L'.symm a, L'.symm b, fun z => IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) M (hL z) (hj _),
    hji.comp L'.injective, fun z => (hc (L' z)).comp
      (Manifold.Orientation.preserves_ofModel_continuousLinearEquiv L' o z)
      (hj.contMDiff.mdifferentiableAt (by simp)) (hL.contMDiff.mdifferentiableAt (by simp)),
    by simpa using ha, by simpa using hb, fun w τ hτ => ?_⟩
  exact hσ ((w.map L'.continuous).cast (by simp) (by simp)) τ hτ

/-- **A ball along a path with two germs.**  In dimension at least three let `σ` be a path between
the centres of two germs of discs `T₀` and `T₁`, and let `f₀` and `f₁` be germs of discs of the
vector space with the same orientations.  Then there is a ball in which `f₀` and `f₁` become `T₀`
and `T₁`, and every path between the centres becomes a path homotopic to `σ`. -/
theorem exists_ball_germs (hE : 2 < finrank ℝ E)
    {o o₀ o₁ : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {oM : Manifold.Orientation 𝓘(ℝ, E) M}
    {T₀ T₁ : E → M} {f₀ f₁ : E → E} (hT₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T₀)
    (hT₁ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T₁) (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁)
    (hT : T₀ 0 ≠ T₁ 0) (hf : f₀ 0 ≠ f₁ 0)
    (oT₀ : (Manifold.Orientation.ofModel 𝓘(ℝ, E) o₀).PreservesAt oM T₀ 0)
    (oT₁ : (Manifold.Orientation.ofModel 𝓘(ℝ, E) o₁).PreservesAt oM T₁ 0)
    (of₀ : (Manifold.Orientation.ofModel 𝓘(ℝ, E) o₀).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) o) f₀ 0)
    (of₁ : (Manifold.Orientation.ofModel 𝓘(ℝ, E) o₁).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) o) f₁ 0) (σ : Path (T₀ 0) (T₁ 0)) :
    ∃ i : E → M, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i ∧ Injective i ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) o).Preserves oM i ∧
      (∀ᶠ x in 𝓝 0, i (f₀ x) = T₀ x) ∧ (∀ᶠ x in 𝓝 0, i (f₁ x) = T₁ x) ∧
      ∀ (w : Path (f₀ 0) (f₁ 0)) (τ : Path (T₀ 0) (T₁ 0)), (∀ t, τ t = i (w t)) →
        τ.Homotopic σ := by
  obtain ⟨j, a, b, hj, hji, hjo, ha, hb, hσ⟩ := exists_ball_path_preserves hE hT σ o oM
  have hemb : IsOpenEmbedding j := .of_continuous_injective_isOpenMap hj.contMDiff.continuous hji
    hj.isLocalHomeomorph.isOpenMap
  have hjf : ∀ {f : E → E} {c : _root_.Orientation ℝ E (Fin (finrank ℝ E))}, ContDiff ℝ ∞ f →
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) c).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, E) o) f 0 →
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) c).PreservesAt oM (j ∘ f) 0 := fun hf hc =>
    (hjo _).comp hc (hj.contMDiff.mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp))
  obtain ⟨Φ, hΦ, hΦe⟩ := Manifold.exists_isPush_forall_comp_eventuallyEq (by lia)
    hemb.isOpen_range (isPreconnected_range hemb.continuous) finite_empty
    (oE := fun k : Bool => cond k o₁ o₀) (f := fun k => j ∘ cond k f₁ f₀)
    (g := fun k => cond k T₁ T₀) (o := oM)
    (Bool.forall_bool.2 ⟨hj.contMDiff.comp hf₀.contMDiff, hj.contMDiff.comp hf₁.contMDiff⟩)
    (Bool.forall_bool.2 ⟨hT₀, hT₁⟩) (Bool.forall_bool.2 ⟨hjf hf₀ of₀, hjf hf₁ of₁⟩)
    (Bool.forall_bool.2 ⟨oT₀, oT₁⟩)
    (Bool.injective_iff.2 (hji.ne hf)) (Bool.injective_iff.2 hT)
    (Bool.forall_bool.2 ⟨by simp, by simp⟩)
    (Bool.forall_bool.2 ⟨by simpa using ⟨a, ha⟩, by simpa using ⟨b, hb⟩⟩)
  rw [sdiff_empty] at hΦ
  refine ⟨Φ ∘ j, fun z => IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) M (hj z) (Φ.isLocalDiffeomorph _),
    Φ.injective.comp hji, fun z => (hΦ.preserves (j z)).comp (hjo z)
      (Φ.contMDiff.mdifferentiableAt (by simp)) (hj.contMDiff.mdifferentiableAt (by simp)),
    hΦe false, hΦe true, fun w τ hτ => ?_⟩
  have hmem : ∀ t, τ t ∈ range j := fun t => by
    rw [hτ]
    exact (hΦ.mem_iff _).2 (mem_range_self _)
  let e : E ≃ₜ range j := hemb.isEmbedding.toHomeomorph
  have he : ∀ t, j (e.symm ⟨τ t, hmem t⟩) = τ t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨τ t, hmem t⟩)
  exact hσ ⟨⟨fun t => e.symm ⟨τ t, hmem t⟩, e.symm.continuous.comp (τ.continuous.subtype_mk hmem)⟩,
    hji (by rw [he, ha, τ.source]), hji (by rw [he, hb, τ.target])⟩ τ fun t => (he t).symm

/-- **A ball along a path with two germs**, in a connected closed bordism of dimension four. -/
theorem exists_ball_germs_closedFour {A : ClosedFour} [ConnectedSpace A.carrier]
    {o o₀ o₁ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    {T₀ T₁ : EuclideanSpace ℝ (Fin 4) → A.carrier}
    {f₀ f₁ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hT₀ : ContMDiff (𝓡 4) (𝓡∂ 4) ∞ T₀) (hT₁ : ContMDiff (𝓡 4) (𝓡∂ 4) ∞ T₁)
    (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁) (hT : T₀ 0 ≠ T₁ 0) (hf : f₀ 0 ≠ f₁ 0)
    (oT₀ : (Manifold.Orientation.ofModel (𝓡 4) o₀).PreservesAt A.orientation T₀ 0)
    (oT₁ : (Manifold.Orientation.ofModel (𝓡 4) o₁).PreservesAt A.orientation T₁ 0)
    (of₀ : (Manifold.Orientation.ofModel (𝓡 4) o₀).PreservesAt
      (Manifold.Orientation.ofModel (𝓡 4) o) f₀ 0)
    (of₁ : (Manifold.Orientation.ofModel (𝓡 4) o₁).PreservesAt
      (Manifold.Orientation.ofModel (𝓡 4) o) f₁ 0) (σ : Path (T₀ 0) (T₁ 0)) :
    ∃ i : EuclideanSpace ℝ (Fin 4) → A.carrier, IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i ∧
      Injective i ∧ (Manifold.Orientation.ofModel (𝓡 4) o).Preserves A.orientation i ∧
      (∀ᶠ x in 𝓝 0, i (f₀ x) = T₀ x) ∧ (∀ᶠ x in 𝓝 0, i (f₁ x) = T₁ x) ∧
      ∀ (w : Path (f₀ 0) (f₁ 0)) (τ : Path (T₀ 0) (T₁ 0)), (∀ t, τ t = i (w t)) →
        τ.Homotopic σ := by
  let d := overEuclideanDiffeomorph A
  have hd := preserves_overEuclideanDiffeomorph A
  have : ConnectedSpace (overEuclidean A).carrier :=
    d.toHomeomorph.surjective.connectedSpace d.continuous
  obtain ⟨i, hi, hii, hio, h₀, h₁, hσ⟩ := exists_ball_germs (by simp) (T₀ := d ∘ T₀)
    (T₁ := d ∘ T₁) (d.contMDiff.comp hT₀) (d.contMDiff.comp hT₁) hf₀ hf₁ (d.injective.ne hT) hf
    ((hd _).comp oT₀ (d.contMDiff.mdifferentiableAt (by simp)) (hT₀.mdifferentiableAt (by simp)))
    ((hd _).comp oT₁ (d.contMDiff.mdifferentiableAt (by simp)) (hT₁.mdifferentiableAt (by simp)))
    of₀ of₁ (σ.map d.continuous)
  refine ⟨d.symm ∘ i, fun z => IsLocalDiffeomorphAt.comp _ _ (hi z) (d.symm.isLocalDiffeomorph _),
    d.symm.injective.comp hii, fun z => (hd.diffeomorph_symm (i z)).comp (hio z)
      (d.symm.contMDiff.mdifferentiableAt (by simp)) (hi.contMDiff.mdifferentiableAt (by simp)),
    h₀.mono fun x hx => ?_, h₁.mono fun x hx => ?_, fun w τ hτ => ?_⟩
  · rw [comp_apply, hx, comp_apply, d.symm_apply_apply]
  · rw [comp_apply, hx, comp_apply, d.symm_apply_apply]
  · exact (hσ w (τ.map d.continuous) fun t => by
      rw [Path.map_coe, comp_apply, hτ, comp_apply, d.apply_symm_apply]).map
      ⟨d.symm, d.symm.continuous⟩

end FurtherTheorems.StableTheory
