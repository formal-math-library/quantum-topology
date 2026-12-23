/-
Diffeomorphisms that keep the circles of a handle are isotopic to sewn ones.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LoopsAfterSurgery
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.QuietData
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShrunkNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TorusTurns
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# Diffeomorphisms that keep the circles of a handle

The surface of a diagram with a torus in the place of a disc is read on a based surface with a
handle. A diffeomorphism that keeps the circle of the handle and its dual circle is isotopic to one
that is a turn of the torus, sewn to a diffeomorphism of the surface of the diagram. On loops the
latter is the diffeomorphism after surgery.

## Main results

* `FurtherProofs.FloerNaturality.NeckPlace.exists_loop_notMem`: loops move off a disc.
* `FurtherProofs.FloerNaturality.exists_sewn_diffeo`: the isotopic diffeomorphism.
-/

open Set Function Metric Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k}

/-- **Loops move off a closed disc.** -/
theorem NeckPlace.exists_loop_notMem (N : NeckPlace E) (hd : F.IsReadOn (E.w m) d)
    (x : FundamentalGroup F F.point) :
    ∃ q : Path F.point F.point, fromPath (.mk q) = x ∧ ∀ t, q t ∉ d '' N.closedDisc := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := .of_locallyPathConnectedSpace
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  let b : OpenPartialHomeomorph ℂ ℂ := .univBall 0 4
  have hb : b.target = (N.coord.coord 0).target :=
    (OpenPartialHomeomorph.univBall_target 0 four_pos).trans N.target.symm
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source 0 4
  have hφ := d.toHomeomorph.isOpenEmbedding.comp
    ((b.trans' (N.coord.coord 0).symm hb).isOpenEmbedding hbs)
  obtain ⟨r, hr, hr'⟩ := ((isCompact_closedBall (0 : ℂ) 2).image_of_continuousOn
    (b.continuousOn_symm.mono (hb.symm ▸ N.target ▸ closedBall_subset_ball
      (by norm_num)))).isBounded.subset_closedBall_lt 0 0
  have hw : F.point ∉ (d ∘ (N.coord.coord 0).symm ∘ b) '' closedBall 0 r := by
    rintro ⟨z, -, hz⟩
    refine disjoint_left.1 N.disjoint ((N.coord.coord 0).map_target (hb ▸ b.map_source
      (hbs ▸ mem_univ z))) (.inr ⟨m, d.injective (hd.map_point.trans hz.symm)⟩)
  obtain ⟨q', hq', h⟩ := q.exists_homotopic_forall_notMem_image_closedBall (by simp) hφ hr.le hw hw
  refine ⟨q', (Path.Homotopic.Quotient.eq.2 h).symm, fun t ht => hq' t ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, ht⟩ := ht
  refine ⟨b.symm z, hr' (mem_image_of_mem _ hz), ?_⟩
  rw [← ht]
  exact congrArg (d ∘ (N.coord.coord 0).symm)
    (b.right_inv (hb ▸ N.target ▸ closedBall_subset_ball (by norm_num) hz))

variable {L₀ L N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
  (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (he : e.curve.range = d' '' (newMap c '' range torusUpper))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))

include hK he hβ in
/-- **Diffeomorphisms that keep the circles of the handle** are isotopic to sewn ones. -/
theorem exists_sewn_diffeo (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2)) {l : ℝ}
    (hL : IsShrunkCoordinate N.coord L.coord l) {g : Diffeo F' F'}
    (hg : g '' K.curve.range = K.curve.range) (hge : g '' e.curve.range = e.curve.range) :
    ∃ (g' : Diffeo F' F') (h : Diffeo F F) (σ : ℂ) (T : AngleTorus → AngleTorus),
      g'.loops = g.loops ∧ K.ActsAs β g' h ∧ IsTorusTurn T σ ∧
      (∀ x ∈ (L.coord.coord 0).source, (readMotion hk hd h).map x ∈ (L.coord.coord 0).source ∧
        L.coord.coord 0 ((readMotion hk hd h).map x) = σ * L.coord.coord 0 x) ∧
      (∀ x ∈ (oldMap c).source, (readMotion (E := N.model hc) hk hd' g').map (oldMap c x) =
        oldMap c ((readMotion hk hd h).map x)) ∧
      ∀ y ∈ (newMap c).source,
        (readMotion (E := N.model hc) hk hd' g').map (newMap c y) = newMap c (T y) := by
  have := E.isOfType.compactSpace
  have := E.isOfType.connectedSpace
  have hl := isShrunkCoordinate_trans hL₀ (isShrunkCoordinate_trans hL hc)
  have hw : E.w m ∉ (L₀.coord.coord 0).source := fun h =>
    disjoint_left.1 L₀.disjoint h (.inr (mem_range_self m))
  let X := readMotion (E := N.model hc) hk hd' g
  let f : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c := X.map
  have hf : ∀ x, g (d' x) = d' (f x) := apply_readMotion (E := N.model hc) hk hd' g
  have hfi : ∀ {A : Set (ModelSurface c)}, g '' (d' '' A) = d' '' A → f '' A = A := by
    intro A h
    refine d'.injective.image_injective (Eq.trans ?_ h)
    rw [← image_comp, ← image_comp]
    exact image_congr fun x _ => (hf x).symm
  obtain ⟨Z, T, σ, Φ, hT, hZw, hZ, hZσ, hΦ, -, hΦ0, hΦw, h1, h2⟩ := exists_isotopic_sewn hl
    (by linarith [hL.le_one]) hw f X.isOrientationPreservingOn (congrFun X.comp_w m)
    (hfi (hK ▸ hg)) (hfi (he ▸ hge))
  replace hT : IsTorusTurn T σ := hT
  -- the isotopy on the based surface
  have hΦ' : IsIsotopyOn (M := ModelSurface c) univ (range (N.model hc).w) Φ :=
    ⟨hΦ, hΦ0, fun _ _ h => (h (mem_univ _)).elim, by
      rintro t _ ⟨j, rfl⟩
      have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
      obtain rfl : m = j := Subsingleton.elim _ _
      exact hΦw t⟩
  obtain ⟨Y, hY, hYt⟩ := exists_motion (E := N.model hc) hΦ'
  obtain ⟨φ, hφ, hφY⟩ := hYt.exists_diffeo (E := N.model hc) hd'
  have hφ' : ∀ x, φ (g (d' x)) = d' (Φ 1 (f x)) := fun x =>
    (congrArg φ (hf x)).trans ((hφY (f x)).trans (congrArg (fun Ψ : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ),
      𝓘(ℝ, ℂ)⟯ ModelSurface c => d' (Ψ (f x))) hY))
  obtain ⟨h, hh⟩ := hd.exists_diffeo (BasedSurface.IsReadOn.comp (v := E.w m) (hZw.symm ▸ hd) hZ)
  have hh' : ∀ x, (readMotion hk hd h).map x = Z x := fun x =>
    d.injective ((apply_readMotion hk hd h x).symm.trans (hh x))
  have hg' : ∀ x, (readMotion (E := N.model hc) hk hd' (g.trans φ)).map x = Φ 1 (f x) := fun x =>
    d'.injective ((apply_readMotion (E := N.model hc) hk hd' (g.trans φ) x).symm.trans (hφ' x))
  refine ⟨g.trans φ, h, σ, T, ?_, Cut.actsAs_of_notMem ?_
    (d.toHomeomorph.isClosedMap _ N.isClosed_closedDisc) (N.exists_loop_notMem hd) ?_, hT,
    fun x hx => ?_, fun x hx => ?_, fun y hy => (hg' _).trans (h2 y hy)⟩
  · rw [Diffeo.loops_trans, Diffeo.loops_of_isTrivial hφ, MonoidHom.id_comp]
  · have hTR : T '' range torusLower = range torusLower := by
      have h' : ∀ y ∈ range torusLower, T y ∈ range torusLower := by
        obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := hT
        exacts [fun _ => id, fun _ => OneHandle.halfTurn_mem_lower]
      exact Subset.antisymm (image_subset_iff.2 h') fun y hy => ⟨_, h' y hy, hT.apply_apply y⟩
    conv_rhs => rw [hK, ← hTR]
    rw [hK, image_image, image_image, image_image, image_image]
    exact image_congr fun y hy => (hφ' _).trans (congrArg d' (h2 y
      (torusCircles_subset_source c hc.target (.inl hy))))
  · intro x hx y hy hxy
    obtain ⟨x, rfl⟩ := d.surjective x
    have hxc : x ∉ (c.coord 0).source := fun h' => hx (mem_image_of_mem d (by
      obtain ⟨h1, h2⟩ := (hc.mem_source x).1 h'
      exact ⟨_, mem_closedBall_zero_iff.2 (by linarith), (N.coord.coord 0).left_inv h1⟩))
    have hxo : x ∈ (oldMap c).source := by
      rw [oldMap_source]
      exact notMem_small_disc c hxc
    have hZc : Z x ∉ (c.coord 0).source := fun h' => by
      obtain ⟨h3, h4⟩ := (hl.mem_source _).1 h'
      have ht : σ * L₀.coord.coord 0 (Z x) ∈ (L₀.coord.coord 0).target := by
        rw [L₀.target, mem_ball_zero_iff, hT.norm_mul_eq]
        linarith [hL.le_one]
      have hn : ‖L₀.coord.coord 0 ((L₀.coord.coord 0).symm (σ * L₀.coord.coord 0 (Z x)))‖ =
          ‖L₀.coord.coord 0 (Z x)‖ := by
        rw [(L₀.coord.coord 0).right_inv ht, hT.norm_mul_eq]
      obtain ⟨h5, h6⟩ := hZσ _ ((L₀.coord.coord 0).map_target ht) (by linarith [hL.le_one])
      rw [(L₀.coord.coord 0).right_inv ht, ← mul_assoc, hT.mul_self, one_mul] at h6
      refine hxc (Z.injective ((L₀.coord.coord 0).injOn h5 h3 h6) ▸ (hl.mem_source _).2
        ⟨(L₀.coord.coord 0).map_target ht, hn.trans_lt h4⟩)
    obtain rfl : y = d' (oldMap c x) := K.cap.leftInvOn.injOn hy (hK ▸ fun ⟨z, hz, h'⟩ =>
      oldMap_notMem_newMap_image c hxo disjoint_torusCoord_source.1 hc.target
        (d'.injective h' ▸ hz)) (hxy.symm.trans (hβ x hxc))
    exact (congrArg β (hh x)).trans ((hβ _ hZc).trans
      (congrArg K.cap.toFun ((hφ' _).trans (congrArg d' (h1 x hxo))).symm))
  · rw [hh']
    obtain ⟨h3, h4⟩ := (hL₀.mem_source x).1 hx
    obtain ⟨h5, h6⟩ := hZσ x h3 (by linarith)
    have h7 : Z x ∈ (L.coord.coord 0).source := (hL₀.mem_source _).2
      ⟨h5, by rwa [h6, hT.norm_mul_eq]⟩
    rw [hL₀.coord_eq x hx, hL₀.coord_eq _ h7, mul_left_comm] at h6
    exact ⟨h7, mul_left_cancel₀ (by norm_num) h6⟩
  · exact (hg' _).trans ((h1 x hx).trans (congrArg (oldMap c) (hh' x).symm))

end FurtherProofs.FloerNaturality
