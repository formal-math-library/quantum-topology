import Canon.Lemmas.FurtherNotions.SingularManifold.CutContinuity
import Canon.Lemmas.FurtherNotions.SingularManifold.Distance
import Canon.Lemmas.FurtherNotions.SingularManifold.FootVectors
import Canon.Lemmas.FurtherNotions.SingularManifold.LinkLinear
import Canon.Lemmas.FurtherNotions.SingularManifold.WallSlides

/-!
# The vectors of the walls

Every tangent vector of a deeper stratum and vector of the link at its label give one vector of the
wall, by the cones at the distance `a / 2`.  It determines them, depends on them continuously and,
at a point, linearly.
-/

open Bundle HigherBord Set Function Filter

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]

variable {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable {C : S.CollarSystem} {i : Fin k} {j : Fin (k + 1)} {h : (j : ℕ) ≤ i}
  {v : TangentBundle (𝓡 (n - (i.succ : ℕ))) (S.Stratum i.succ)} {q : PointVector}
  {w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)}

/-- Every tangent vector of the deeper stratum and vector of the link at its label give a vector of
the wall. -/
theorem exists_isWallVector (hS : S.IsSingularManifold) (C : S.CollarSystem) (h : (j : ℕ) ≤ i)
    (v : TangentBundle (𝓡 (n - (i.succ : ℕ))) (S.Stratum i.succ)) {q : PointVector}
    (hq : (S.label v.1, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h)) :
    ∃ w, C.IsWallVector h v q w := by
  have ha := C.pos
  obtain ⟨z, hz⟩ : ∃ z : (X.bundle j).Total,
      ((q, (0, S.frame i.succ v)), z) ∈ X.link i (linkIdx h) := by
    obtain ⟨⟨⟨e, b, ⟨x₀, ξ⟩⟩, z⟩, hz, he⟩ := id hq
    obtain ⟨hx₀, rfl⟩ := Prod.ext_iff.1 he
    have h1 : (S.frame i.succ v).proj = x₀ := (S.proj_frame v.1 v.2).trans hx₀.symm
    obtain ⟨w', hw'⟩ : ∃ w' : (X.bundle i.succ).Fiber x₀, S.frame i.succ v = ⟨x₀, w'⟩ := by
      generalize S.frame i.succ v = ζ at h1
      obtain ⟨b', w'⟩ := ζ
      obtain rfl : b' = x₀ := h1
      exact ⟨w', rfl⟩
    rw [hw']
    exact X.exists_link_value i (linkIdx h) hz 0 w'
  have he : ∀ p < (i : ℕ) - j, 0 ≤ q.1 p := fun p hp => nonneg_of_mem_linkVectors hq hp
  have hz' := (C.offWalls_mem_link h he).2 hz
  have hs : (C.offWalls (i - j) q.1, v.1) ∈ S.linkPoints i (linkIdx h) :=
    X.zero_vector_mem_linkVectors i _ (e := (C.offWalls (i - j) q.1, q.2))
      ⟨_, hz', Prod.ext (S.proj_frame v.1 v.2) rfl⟩
  have ho := offWalls_mem_openLinkPoints h (fun _ => nonneg_of_mem_linkVectors hq) hs
  have hwid : C.a / 2 < S.width v.1 := by linarith [C.lt_width v.1]
  let y : S.Stratum j := ⟨S.cone i (C.a / 2, .mk (linkIdx h) ⟨_, hs⟩),
    hS.codim_cone i (linkIdx h) _ _ ho (by linarith) hwid⟩
  obtain ⟨w, hw, -⟩ := C.frame_cone i j h ⟨v.1⟩ _ ho (C.a / 2) (by linarith) (by linarith) y rfl
    q.2 0 v.2 z hz'
  exact ⟨⟨y, w⟩, ⟨hs, rfl⟩, by rw [hw]; exact hz'⟩

/-- The vector of the wall is determined. -/
theorem IsWallVector.unique (hw : C.IsWallVector h v q w)
    {w' : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)} (hw' : C.IsWallVector h v q w') :
    w = w' := by
  obtain ⟨⟨_, h2⟩, h3⟩ := hw
  obtain ⟨⟨_, h2'⟩, h3'⟩ := hw'
  exact S.eq_of_frame_eq (Subtype.ext (h2.trans h2'.symm))
    (StructuredSingularityDatum.eq_of_mem_link h3 h3')

/-- The vector of the wall is at the distance `a / 2`, over the vector of the deeper stratum. -/
theorem IsWallVector.tangentMap_foot (hw : C.IsWallVector h v q w)
    (hq : (S.label v.1, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h)) :
    C.height i j w.1 = C.a / 2 ∧ mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) (C.height i j) w.1 w.2 = 0 ∧
      tangentMap (𝓡 (n - (j : ℕ))) (𝓡 (n - (i.succ : ℕ))) (C.foot i j ⟨v.1⟩) w = v := by
  have ha := C.pos
  obtain ⟨⟨hs, hy⟩, hz⟩ := hw
  have ho := offWalls_mem_openLinkPoints h (fun _ => nonneg_of_mem_linkVectors hq) hs
  have h1 := C.apply_cone i j h ⟨v.1⟩ _ ho (C.a / 2) (by linarith) (by linarith) w.1 hy
  obtain ⟨w', hw', h2, h3⟩ := C.frame_cone i j h ⟨v.1⟩ _ ho (C.a / 2) (by linarith) (by linarith)
    w.1 hy q.2 0 v.2 _ hz
  obtain rfl : w' = w.2 := S.frame_injective w.1 hw'
  exact ⟨h1.1, h2, h3⟩

/-- The vectors of the wall are in the cut-open stratum. -/
theorem IsWallVector.mem_core (hw : C.IsWallVector h v q w)
    (hq : (S.label v.1, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h))
    (hv : v.1 ∈ C.core i.succ) : w.1 ∈ C.core j := by
  have ha := C.pos
  obtain ⟨h1, -, h2⟩ := hw.tangentMap_foot hq
  intro i' hi'
  rcases lt_trichotomy i' i with hi | rfl | hi
  · obtain ⟨⟨hs, hy⟩, -⟩ := hw
    rw [(C.height_link i i' j hi' hi _ (offWalls_mem_openLinkPoints h
      (fun _ => nonneg_of_mem_linkVectors hq) hs) _ (by linarith)
      (by linarith) w.1 hy).1]
    refine le_min ?_ (by linarith)
    refine (half_le_squeeze (X.radialCoord_nonneg hq (i' := ⟨i', hi⟩) hi')).trans_eq ?_
    exact (if_pos (radialCoord_lt_sub (i := ⟨i', hi⟩) hi')).symm
  · exact h1.ge
  · rw [← C.height_foot i' i j h hi ⟨v.1⟩ w.1 (by linarith)]
    exact (congrArg (fun u => C.a / 2 ≤ C.height i' i.succ u.1) h2).mpr (hv i' hi)

/-- The vector of the wall determines those of the deeper stratum and of the link. -/
theorem IsWallVector.eq_of_eq (hS : S.IsSingularManifold) (hw : C.IsWallVector h v q w)
    (hq : (S.label v.1, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h))
    {v' : TangentBundle (𝓡 (n - (i.succ : ℕ))) (S.Stratum i.succ)} {q' : PointVector}
    (hw' : C.IsWallVector h v' q' w) : v = v' ∧ q = q' := by
  have ha := C.pos
  obtain ⟨⟨hs, hy⟩, hz⟩ := hw
  obtain ⟨⟨hs', hy'⟩, hz'⟩ := hw'
  obtain ⟨-, h1⟩ := hS.eq_of_cone_mk_eq (offWalls_mem_openLinkPoints h
      (fun _ => nonneg_of_mem_linkVectors hq) hs) (by linarith)
    (by linarith [C.lt_width v.1]) (by linarith) (by linarith [C.lt_width v'.1]) (hy.symm.trans hy')
  obtain ⟨h2, h3⟩ := Prod.mk_inj.1 (congrArg Subtype.val h1)
  have h4 : q.1 = q'.1 := mapFirst_injective (LeftInverse.injective (g := stretch C.a)
    fun _ => stretch_squeeze) _ h2
  obtain ⟨x, v⟩ := v
  obtain ⟨x', v'⟩ := v'
  obtain rfl : x = x' := h3
  obtain ⟨h5, h6⟩ := X.eq_of_link_value_eq i (linkIdx h) hz hz' h2
    ((S.proj_frame x v).trans (S.proj_frame x v').symm)
  exact ⟨congrArg _ (S.frame_injective x (congrArg Prod.snd h6)),
    Prod.ext h4 (Prod.mk_inj.1 h5).2⟩

/-- Vectors of a wall converge when those of the deeper stratum and of the links do. -/
theorem IsWallVector.tendsto (hS : S.IsSingularManifold) (hw : C.IsWallVector h v q w)
    {α : Type*} {l : Filter α}
    {v' : α → TangentBundle (𝓡 (n - (i.succ : ℕ))) (S.Stratum i.succ)} {q' : α → PointVector}
    {w' : α → TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)}
    (hw' : ∀ x, C.IsWallVector h (v' x) (q' x) (w' x)) (hv : Tendsto v' l (𝓝 v))
    (hqq : Tendsto q' l (𝓝 q)) : Tendsto w' l (𝓝 w) := by
  have ha := C.pos
  have hoff : Continuous (C.offWalls (i - j)) := by
    refine continuous_pi fun p => ?_
    unfold offWalls mapFirst
    split_ifs
    · exact continuous_squeeze.comp (continuous_apply p)
    · exact continuous_apply p
  have hvb : Tendsto (fun x => (v' x).1) l (𝓝 v.1) :=
    ((FiberBundle.continuous_proj _ _).tendsto _).comp hv
  have ho1 : Tendsto (fun x => C.offWalls (i - j) (q' x).1) l (𝓝 (C.offWalls (i - j) q.1)) :=
    ((hoff.comp continuous_fst).tendsto _).comp hqq
  refine tendsto_of_tendsto_fibrewise (S.continuous_frame j) (fun x => ?_) ?_ ?_
  · obtain ⟨b, e, he⟩ := S.frame_linear j x
    exact ⟨b, e.toLinearMap, e.injective, he⟩
  · obtain ⟨⟨hs, hy⟩, -⟩ := hw
    choose hs' hy' using fun x => (hw' x).1
    let f : α → ↥(S.coneSet i ∩ {p | 0 < p.1}) := fun x => ⟨(C.a / 2, .mk (linkIdx h) ⟨_, hs' x⟩),
      ⟨by simp only; linarith, show C.a / 2 < S.width (v' x).1 by linarith [C.lt_width (v' x).1]⟩,
      show 0 < C.a / 2 by linarith⟩
    let f₀ : ↥(S.coneSet i ∩ {p | 0 < p.1}) := ⟨(C.a / 2, .mk (linkIdx h) ⟨_, hs⟩),
      ⟨by simp only; linarith, show C.a / 2 < S.width v.1 by linarith [C.lt_width v.1]⟩,
      show 0 < C.a / 2 by linarith⟩
    have hmk : Continuous (GluedSpace.mk (P := S.linkPoints i) (linkIdx h)) :=
      continuous_quot_mk.comp continuous_sigmaMk
    have hf : Tendsto f l (𝓝 f₀) := tendsto_subtype_rng.2 (tendsto_const_nhds.prodMk_nhds
      ((hmk.tendsto _).comp (tendsto_subtype_rng.2 (ho1.prodMk_nhds hvb))))
    refine tendsto_subtype_rng.2 ?_
    rw [hy]
    exact (((hS.isOpenEmbedding_cone i).continuous.tendsto f₀).comp hf).congr fun x => (hy' x).symm
  · obtain ⟨F, hF, hFe⟩ := (X.isLinkBundle i).1 (linkIdx h)
    have hval : ∀ {v q w}, C.IsWallVector h v q w →
        ∃ hm : ((C.offWalls (i - j) q.1, q.2), ((0 : ℝ), S.frame i.succ v)) ∈
          Prod.fst '' X.link i (linkIdx h), S.frame j w = F ⟨_, hm⟩ := fun {v q w} hw => by
      obtain ⟨⟨p, hp⟩, he⟩ := hFe.subset hw.2
      obtain ⟨rfl, h2⟩ := Prod.mk_inj.1 he
      exact ⟨hp, h2.symm⟩
    obtain ⟨hm, h1⟩ := hval hw
    choose hm' h1' using fun x => hval (hw' x)
    rw [h1]
    refine (((hF.tendsto _).comp (f := fun x => ⟨_, hm' x⟩)) ?_).congr fun x => (h1' x).symm
    exact tendsto_subtype_rng.2 ((ho1.prodMk_nhds ((continuous_snd.tendsto _).comp hqq)).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (((S.continuous_frame i.succ).tendsto _).comp hv)))

/-- The vectors of a wall at a point are linear in those of the deeper stratum and of the links. -/
theorem IsWallVector.smul_add {x : S.Stratum i.succ} {y : S.Stratum j} {e u u' : ℕ → ℝ}
    {v v' : TangentSpace (𝓡 (n - (i.succ : ℕ))) x} {w w' : TangentSpace (𝓡 (n - (j : ℕ))) y}
    (hw : C.IsWallVector h ⟨x, v⟩ (e, u) ⟨y, w⟩) (hw' : C.IsWallVector h ⟨x, v'⟩ (e, u') ⟨y, w'⟩)
    (c d : ℝ) : C.IsWallVector h ⟨x, c • v + d • v'⟩ (e, c • u + d • u') ⟨y, c • w + d • w'⟩ := by
  obtain ⟨b, L, hL⟩ := S.frame_linear i.succ x
  obtain ⟨b', L', hL'⟩ := S.frame_linear j y
  have h1 := hw.2
  have h2 := hw'.2
  rw [hL, hL'] at h1 h2
  refine ⟨hw.1, ?_⟩
  rw [hL, hL', map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simpa using X.smul_add_mem_link h1 h2 c d

variable {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ}

/-- The vector of the cut-open stratum is linear in the tangent vector. -/
theorem snd_cut_smul_add (C : S.CollarSystem) (β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ) (r : ℕ)
    {y : S.Stratum j} (w w' : TangentSpace (𝓡 (n - (j : ℕ))) y) (c d : ℝ) :
    (C.cut β r j ⟨y, c • w + d • w'⟩).2 =
      c • (C.cut β r j ⟨y, w⟩).2 + d • (C.cut β r j ⟨y, w'⟩).2 := by
  funext p
  show extendZero r (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, Fin r → ℝ) (C.coords β r j) y
    (c • w + d • w')) p = c * extendZero r _ p + d * extendZero r _ p
  rw [map_add, map_smul, map_smul]
  unfold extendZero
  split_ifs
  · rfl
  · simp

end ConeMaps.CollarSystem

end CobordismSingularities
