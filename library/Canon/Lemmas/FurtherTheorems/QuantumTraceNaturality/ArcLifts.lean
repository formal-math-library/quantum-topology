/-
The lifts of an upward arc along a cut.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.SeparatedArcs
import Canon.Lemmas.Skein.SLnCut.LiftsDrawing
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse
import Canon.Lemmas.Skein.SLnCut.ModelCurve
import Canon.Lemmas.Skein.SLnCut.PlugCongr
import Canon.QuantumTrace.SLn.TriangleMap.Basic

/-!
# The lifts of an upward arc along a cut

An arc of a surface is cut by a wall into pieces, which are arcs of the cut surface.

## Main results

* `FurtherTheorems.QuantumTraceNaturality.exists_isArcs_of_isSimpleArc`: a simple stated arc is an
  upward arc.
* `FurtherTheorems.QuantumTraceNaturality.IsPieces.lifts_eq_image`: the lifts of an upward arc are the
  webs of its pieces with matching states.
-/

open scoped Manifold ContDiff Topology
open Set Function

universe u

noncomputable section

namespace FurtherTheorems.QuantumTraceNaturality

open Skein

variable {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] {pr : S₀ → S} {A : Set S} {c : ℝ → S} {m n : ℕ}

/-- Two webs with the same points and vertices are equal if every end point has the same state in
both. -/
theorem eq_of_frames_eq {W W' : FramedWeb (𝓡∂ 2) S n} (hf : W.frames = W'.frames)
    (hv : W.vertices = W'.vertices) (hs : ∀ p ∈ W.carrier, p.1 ∈ (𝓡∂ 2).boundary S →
      ∃ k, p ∈ W.states k ∧ p ∈ W'.states k) : W = W' := by
  have hc : W.carrier = W'.carrier := congrArg (Sigma.fst '' ·) hf
  refine FramedWeb.ext hf hv (funext fun k => Set.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩)
  · obtain ⟨h1, h2⟩ := W.states_subset hp
    obtain ⟨k', h3, h4⟩ := hs p h1 h2
    rwa [(W.existsUnique_states h1 h2).unique hp h3]
  · obtain ⟨h1, h2⟩ := W'.states_subset hp
    obtain ⟨k', h3, h4⟩ := hs p (hc ▸ h1) h2
    rwa [(W'.existsUnique_states h1 h2).unique hp h4]

/-- Upward arcs with different states are different webs. -/
theorem riseWeb_injective {γ : Fin m → ℝ → S} {θ : Fin m → ℝ → ℝ} {above : Fin m → Fin m → Prop}
    (hγ : RiseArcs.IsArcs (𝓡∂ 2) γ) (h : RiseArcs.IsSeparated (𝓡∂ 2) γ θ above) :
    Injective (RiseArcs.riseWeb (n := n) hγ h) := fun s s' e => funext fun j => funext fun b => by
  have hmem : ∀ s : Fin m → Bool → Fin n, (γ j (endTime b), θ j (endTime b)) ∈
      (RiseArcs.riseWeb hγ h s).states (s j b) := fun s =>
    ⟨(hγ.mem_boundary_iff j _ (endTime_mem_Icc b)).2 (by cases b <;> simp [endTime]), (j, b), rfl,
      rfl⟩
  have h1 := FramedWeb.states_subset _ (hmem s)
  exact (FramedWeb.existsUnique_states _ h1.1 h1.2).unique (hmem s) (e ▸ hmem s')

/-- **A simple stated arc is an upward arc.** -/
theorem exists_isArcs_of_isSimpleArc {W : FramedWeb (𝓡∂ 2) S n} {X Y : Set S} {s t : Fin n}
    (hW : W.IsSimpleArc X Y s t) (hX : X ⊆ (𝓡∂ 2).boundary S) (hY : Y ⊆ (𝓡∂ 2).boundary S) :
    ∃ (c : ℝ → S) (η : ℝ → ℝ), RiseArcs.IsArcs (𝓡∂ 2) (fun _ : Fin 1 => c) ∧
      ContDiffOn ℝ ∞ η (Icc 0 1) ∧
      W.frames = framedPoints (verticalCurve (𝓡∂ 2) c η) (Icc 0 1) ∧ W.vertices = ∅ ∧
      (∀ r ∈ Icc (0 : ℝ) 1, (c r, η r) ∈ W.carrier) ∧ c 0 ∈ X ∧ c 1 ∈ Y ∧
      ∀ b : Bool, (c (endTime b), η (endTime b)) ∈ W.states (bif b then t else s) := by
  obtain ⟨γ, hp, hfr, hv, hst, h0, h1, hinj, hup⟩ := hW
  obtain ⟨⟨hsm, -, hli⟩, hint⟩ := hp.2.1 0
  set c : ℝ → S := fun r => (γ r).proj.1 with hc
  set η : ℝ → ℝ := fun r => (γ r).proj.2 with hη
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Icc 0 1) := contMDiff_fst.comp_contMDiffOn hsm
  have hηs : ContDiffOn ℝ ∞ η (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hsm)
  have hb : ∀ b : Bool, c (endTime b) ∈ (𝓡∂ 2).boundary S := fun b => by
    cases b
    exacts [hX h0, hY h1]
  have key₀ : ∀ (v : EuclideanSpace ℝ (Fin 2) × ℝ) (a : ℝ),
      ((0 : EuclideanSpace ℝ (Fin 2)), a) = (0 : ℝ) • v + (0, a) := fun v a => by simp
  have key₁ : ∀ (v : EuclideanSpace ℝ (Fin 2) × ℝ) (a : ℝ),
      ((0 : EuclideanSpace ℝ (Fin 2)), a) = a • (0, (1 : ℝ)) + (0 : ℝ) • v := fun v a => by simp
  refine ⟨c, η, ⟨fun _ => hcs, fun _ r hr hz => ?_, fun _ => hinj, fun _ r hr => ?_⟩, hηs, ?_, ?_,
    fun r hr => (FramedWeb.mem_carrier_iff_of_frames_eq hfr).2 (.inr ⟨0, r, hr, rfl⟩), h0, h1,
    fun b => ?_⟩
  · choose a ha hau using hup
    refine fst_ne_zero_of_linearIndependent (a := 0) (r := a r hr) (hli r hr)
      ((hau r hr).trans (key₀ _ _)) ?_
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) r :=
      (uniqueDiffOn_Icc_zero_one r hr).uniqueMDiffWithinAt
    have h2 := mfderivWithin_prodMk ((hcs r hr).mdifferentiableWithinAt (by simp))
      ((contMDiffOn_iff_contDiffOn.2 hηs r hr).mdifferentiableWithinAt (by simp)) hu
    have h3 : (curveVelocity γ (Icc 0 1) r : EuclideanSpace ℝ (Fin 2) × ℝ).1 =
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) r (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) :=
      congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => (L 1).1) h2
    exact h3.trans (by rw [hz]; rfl)
  · constructor
    · intro hrb
      by_contra hne
      push Not at hne
      have h2 := hint r ⟨lt_of_le_of_ne hr.1 (Ne.symm hne.1), lt_of_le_of_ne hr.2 hne.2⟩
      rw [← (𝓡∂ 2).compl_boundary] at h2
      exact h2 hrb
    · rintro (rfl | rfl)
      exacts [hb false, hb true]
  · rw [hfr, webFrames, iUnion_of_empty, empty_union, iUnion_const]
    choose! a ha hau using hup
    exact framedPoints_eq_of_framing (a := 0) ha (fun r _ => rfl) fun r hr =>
      (hau r hr).trans (key₁ _ _)
  · rw [hv]
    refine eq_empty_of_forall_notMem fun p ⟨hp, z, hz⟩ => ?_
    rw [← hz, ← (𝓡∂ 2).compl_boundary] at hp
    exact hp (hb z.2)
  · rw [hst]
    exact ⟨hb b, (0, b), rfl, rfl⟩

/-- A piece of a curve which meets the wall at most at its ends lifts to the cut surface. -/
theorem exists_piece [T2Space S₀] (hj : IsCutMap pr A) {lo hi : ℝ} (h : lo < hi)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Icc lo hi)) (hA : ∀ t ∈ Ioo lo hi, c t ∉ A) :
    ∃ g : ℝ → S₀, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, pr (g r) = c (affineTime lo hi r) := by
  have haff : ContDiff ℝ ∞ (affineTime lo hi) := by
    unfold affineTime
    fun_prop
  have hm : MapsTo (affineTime lo hi) (Icc 0 1) (Icc lo hi) := fun r hr =>
    image_affineTime h ▸ mem_image_of_mem _ hr
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c ∘ affineTime lo hi) (Icc 0 1) :=
    hc.comp haff.contMDiff.contMDiffOn hm
  have hpos : (0 : ℝ) < hi - lo := sub_pos.2 h
  obtain ⟨g, hg, hgc⟩ := exists_continuousOn_lift_of_convex hj.isClosedMap hj.surjective
    hj.finite_preimage (convex_Ioo (0 : ℝ) 1) Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]) hs.continuousOn
    (fun r hr x x' hx hx' => hj.eq_of_notMem_wall (hx.trans hx'.symm) (by
      rw [hx]
      refine hA _ ⟨?_, ?_⟩ <;> simp only [affineTime] <;> nlinarith [hr.1, hr.2]))
  exact ⟨g, contMDiffOn_of_comp hj.contMDiff hj.injective_mfderiv hg
    (hs.congr fun r hr => hgc r hr), hgc⟩

/-- The arcs `g` are the pieces of the arc `c` between the times `lo` and `hi`. -/
structure IsPieces (pr : S₀ → S) (c : ℝ → S) (lo hi : Fin m → ℝ) (g : Fin m → ℝ → S₀) : Prop where
  /-- The times are in order. -/
  lt : ∀ j, lo j < hi j
  /-- The times are times of the arc. -/
  subset : ∀ j, Icc (lo j) (hi j) ⊆ Icc 0 1
  /-- The pieces are smooth. -/
  contMDiffOn : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (g j) (Icc 0 1)
  /-- The pieces lie over the arc. -/
  map : ∀ j, ∀ r ∈ Icc (0 : ℝ) 1, pr (g j r) = c (affineTime (lo j) (hi j) r)
  /-- The pieces cover the preimage of the arc. -/
  exists_eq : ∀ z, pr z ∈ c '' Icc 0 1 → ∃ j, ∃ r ∈ Icc (0 : ℝ) 1, g j r = z

namespace IsPieces

variable {lo hi : Fin m → ℝ} {g : Fin m → ℝ → S₀} {η : ℝ → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S₀] in
/-- The oriented framed points over the arc are those of its pieces. -/
theorem preimage_framedPoints (h : IsPieces pr c lo hi g) (hj : IsCutMap pr A)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Icc 0 1)) (hinj : InjOn c (Icc 0 1))
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) :
    tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⁻¹'
        framedPoints (verticalCurve (𝓡∂ 2) c η) (Icc 0 1) =
      ⋃ j, framedPoints (verticalCurve (𝓡∂ 2) (g j) (η ∘ affineTime (lo j) (hi j)))
        (Icc 0 1) := by
  have hm : ∀ j, ∀ r ∈ Icc (0 : ℝ) 1, affineTime (lo j) (hi j) r ∈ Icc (lo j) (hi j) :=
    fun j r hr => image_affineTime (h.lt j) ▸ mem_image_of_mem _ hr
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun t => (verticalCurve (𝓡∂ 2) c η t).proj) (Icc 0 1) t := fun t ht =>
    ((hc t ht).mdifferentiableWithinAt (by simp)).prodMk
      ((hη.contMDiffOn t ht).mdifferentiableWithinAt (by simp))
  have haff : ∀ j, ContDiffOn ℝ ∞ (η ∘ affineTime (lo j) (hi j)) (Icc 0 1) := fun j =>
    hη.comp (by unfold affineTime; fun_prop) fun r hr => h.subset j (hm j r hr)
  -- the image of the framed points of a piece
  have key : ∀ j, tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ)) ''
      framedPoints (verticalCurve (𝓡∂ 2) (g j) (η ∘ affineTime (lo j) (hi j))) (Icc 0 1) =
      {x | ∃ t ∈ Icc (lo j) (hi j), ∃ a b d : ℝ, 0 < a ∧ 0 < b ∧
        x = ⟨(verticalCurve (𝓡∂ 2) c η t).proj,
          a • curveVelocity (verticalCurve (𝓡∂ 2) c η) (Icc 0 1) t,
          b • (verticalCurve (𝓡∂ 2) c η t).2 +
            d • curveVelocity (verticalCurve (𝓡∂ 2) c η) (Icc 0 1) t⟩} := fun j => by
    rw [← framedPoints_comp_affine (h.lt j) (h.subset j) fun t ht => hd t (h.subset j ht),
      ← framedPoints_mapCurve
        (fun t _ => (hj.contMDiff.prodMap contMDiff_id).mdifferentiableAt (by simp))
        (fun t ht => ((h.contMDiffOn j t ht).mdifferentiableWithinAt (by simp)).prodMk
          (((haff j).contMDiffOn t ht).mdifferentiableWithinAt (by simp)))
        uniqueDiffOn_Icc_zero_one.uniqueMDiffOn]
    refine framedPoints_eq_of_eqOn fun t ht => tangentBundle_ext ?_ ?_
    · exact Prod.ext (h.map j t ht) rfl
    · exact hj.mfderiv_prodMap_vertical _ 1
  ext x
  constructor
  · rintro ⟨t, ht, a, b, d, ha, hb, hx⟩
    have hx1 : pr x.1.1 = c t := congrArg (fun y => y.1.1) hx
    obtain ⟨j, r, hr, hz⟩ := h.exists_eq x.1.1 ⟨t, ht, hx1.symm⟩
    have htr : affineTime (lo j) (hi j) r = t :=
      hinj (h.subset j (hm j r hr)) ht (by rw [← h.map j r hr, hz, hx1])
    obtain ⟨y, hy, hyx⟩ := (key j).ge ⟨t, htr ▸ hm j r hr, a, b, d, ha, hb, hx⟩
    obtain ⟨r', hr', a', b', d', ha', hb', rfl⟩ := hy
    have h1 : c (affineTime (lo j) (hi j) r') = c t := by
      rw [← h.map j r' hr', ← hx1]
      exact congrArg (fun y => y.1.1) hyx
    have h2 : r' = r := by
      have h3 := (hinj (h.subset j (hm j r' hr')) ht h1).trans htr.symm
      simp only [affineTime, add_right_inj] at h3
      exact mul_right_cancel₀ (sub_pos.2 (h.lt j)).ne' h3
    subst h2
    refine mem_iUnion.2 ⟨j, r', hr', a', b', d', ha', hb', ?_⟩
    obtain ⟨p, v, w⟩ := x
    obtain rfl : p = (verticalCurve (𝓡∂ 2) (g j) (η ∘ affineTime (lo j) (hi j)) r').proj := by
      refine Prod.ext hz.symm ?_
      exact (congrArg (fun y => y.1.2) hyx).symm
    exact (tangentPairMap_injective (hj.bijective_mfderiv_prodMap _).1 hyx).symm
  · intro hx
    obtain ⟨j, hx⟩ := mem_iUnion.1 hx
    obtain ⟨t, ht, h1⟩ := (key j).le (mem_image_of_mem _ hx)
    exact ⟨t, h.subset j ht, h1⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S₀] in
/-- The pieces of an arc cut where it meets the wall are arcs of the cut surface. -/
theorem isArcs (h : IsPieces pr c lo hi g) (hj : IsCutMap pr A)
    (hc : RiseArcs.IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hend : ∀ j, ∀ r ∈ Icc (0 : ℝ) 1, (c (affineTime (lo j) (hi j) r) ∈ (𝓡∂ 2).boundary S ∨
      c (affineTime (lo j) (hi j) r) ∈ A) ↔ r = 0 ∨ r = 1) :
    RiseArcs.IsArcs (𝓡∂ 2) g := by
  have hm : ∀ j, ∀ r ∈ Icc (0 : ℝ) 1, affineTime (lo j) (hi j) r ∈ Icc (0 : ℝ) 1 :=
    fun j r hr => h.subset j (image_affineTime (h.lt j) ▸ mem_image_of_mem _ hr)
  refine ⟨h.contMDiffOn, fun j r hr h0 => ?_, fun j r hr r' hr' e => ?_, fun j r hr => ?_⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) r :=
      (uniqueDiffOn_Icc_zero_one r hr).uniqueMDiffWithinAt
    have e1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c ∘ affineTime (lo j) (hi j)) (Icc 0 1) r = 0 := by
      rw [← mfderivWithin_congr (f := c ∘ affineTime (lo j) (hi j)) (f₁ := pr ∘ g j) (h.map j)
        (h.map j r hr), mfderiv_comp_mfderivWithin r (hj.contMDiff.mdifferentiableAt (by simp))
          ((h.contMDiffOn j r hr).mdifferentiableWithinAt (by simp)) hu, h0,
        ContinuousLinearMap.comp_zero]
      rfl
    have e2 := curveVelocity_comp_affine (J := 𝓡∂ 2) (F := fun t => ⟨c t, 0⟩) (h.lt j) hr
      (h.subset j) ((hc.contMDiffOn 0 _ (hm j r hr)).mdifferentiableWithinAt (by simp))
    have e3 : (hi j - lo j) • (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1)
        (affineTime (lo j) (hi j) r) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 :=
      e2.symm.trans (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) e1)
    exact hc.velocity_ne_zero 0 _ (hm j r hr) (ContinuousLinearMap.ext_ring
      ((smul_eq_zero.1 e3).resolve_left (sub_pos.2 (h.lt j)).ne'))
  · have h1 := hc.injOn 0 (hm j r hr) (hm j r' hr') (by
      rw [← h.map j r hr, ← h.map j r' hr', e])
    simp only [affineTime, add_right_inj] at h1
    exact mul_right_cancel₀ (sub_pos.2 (h.lt j)).ne' h1
  · rw [hj.mem_boundary_iff, h.map j r hr, hend j r hr]

variable {above : Fin m → Fin m → Prop} {W : FramedWeb (𝓡∂ 2) S n}

/-- **The lifts of an upward arc** are the webs of its pieces with states which agree with those of
the arc at its ends and with each other at glued ends. -/
theorem lifts_eq_image (h : IsPieces pr c lo hi g) (hj : IsCutMap pr A)
    (hc : RiseArcs.IsArcs (𝓡∂ 2) fun _ : Fin 1 => c) (hη : ContDiffOn ℝ ∞ η (Icc 0 1))
    (hg : RiseArcs.IsArcs (𝓡∂ 2) g)
    (hsep : RiseArcs.IsSeparated (𝓡∂ 2) g (fun j => η ∘ affineTime (lo j) (hi j)) above)
    (hfr : W.frames = framedPoints (verticalCurve (𝓡∂ 2) c η) (Icc 0 1)) (hv : W.vertices = ∅) :
    W.lifts pr = (RiseArcs.riseWeb hg hsep) '' {σ | (∀ j b, pr (g j (endTime b)) ∈
        (𝓡∂ 2).boundary S → (pr (g j (endTime b)), η (affineTime (lo j) (hi j) (endTime b))) ∈
          W.states (σ j b)) ∧
      ∀ j b j' b', pr (g j (endTime b)) = pr (g j' (endTime b')) → σ j b = σ j' b'} := by
  set e : Fin m → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S₀ × ℝ) := fun j =>
    verticalCurve (𝓡∂ 2) (g j) (η ∘ affineTime (lo j) (hi j)) with he
  have hb : ∀ x : Fin m × Bool, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S₀ := fun x =>
    (hg.mem_boundary_iff x.1 _ (endTime_mem_Icc x.2)).2 (by cases x.2 <;> simp [endTime])
  have hF : webFrames (Fin.elim0 : Fin 0 → _) e =
      tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⁻¹' W.frames := by
    rw [hfr, h.preimage_framedPoints hj (hc.contMDiffOn 0) (hc.injOn 0) hη, webFrames,
      iUnion_of_empty, empty_union]
  have hV : webVertices e = Prod.map pr id ⁻¹' W.vertices := by
    rw [hv, preimage_empty]
    refine eq_empty_of_forall_notMem fun p ⟨hp, x, hx⟩ => ?_
    rw [← hx, ← (𝓡∂ 2).compl_boundary] at hp
    exact hp (hb x)
  have hend : ∀ {U : FramedWeb (𝓡∂ 2) S₀ n}, U.frames = webFrames (Fin.elim0 : Fin 0 → _) e →
      ∀ p ∈ U.carrier, p.1 ∈ (𝓡∂ 2).boundary S₀ → ∃ x, (endFrame e x).proj = p := by
    intro U hU p hp hpb
    obtain ⟨⟨i, -⟩⟩ | ⟨j, t, ht, rfl⟩ := (FramedWeb.mem_carrier_iff_of_frames_eq hU).1 hp
    · exact i.elim0
    · obtain rfl | rfl := (hg.mem_boundary_iff j t ht).1 hpb
      · exact ⟨(j, false), rfl⟩
      · exact ⟨(j, true), rfl⟩
  have hR : ∀ σ : Fin m → Bool → Fin n, (RiseArcs.riseWeb hg hsep σ).frames =
      tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⁻¹' W.frames := fun _ => hF
  have hRv : ∀ σ : Fin m → Bool → Fin n, (RiseArcs.riseWeb hg hsep σ).vertices =
      Prod.map pr id ⁻¹' W.vertices := fun _ => hV
  have hRe : ∀ (σ : Fin m → Bool → Fin n), ∀ p ∈ (RiseArcs.riseWeb hg hsep σ).carrier,
      p.1 ∈ (𝓡∂ 2).boundary S₀ → ∃ x, (endFrame e x).proj = p := fun _ => hend rfl
  have hRs : ∀ (σ : Fin m → Bool → Fin n) x,
      (endFrame e x).proj ∈ (RiseArcs.riseWeb hg hsep σ).states (σ x.1 x.2) :=
    fun σ x => ⟨hb x, x, rfl, rfl⟩
  ext U
  constructor
  · intro hU
    have hUf : U.frames = webFrames (Fin.elim0 : Fin 0 → _) e := hU.1.trans hF.symm
    choose σ hσ hσu using fun x =>
      U.existsUnique_states (FramedWeb.endFrame_mem_carrier hUf x) (hb x)
    refine ⟨fun j b => σ (j, b), ⟨fun j b hS =>
      (hU.2.2.1 _ (endFrame e (j, b)).proj hS).1 (hσ (j, b)), fun j b j' b' hpr => ?_⟩,
      eq_of_frames_eq ((hR _).trans hU.1.symm) ((hRv _).trans hU.2.1.symm) fun p hp hpb => ?_⟩
    · have ht := hc.injOn 0
        (h.subset j (image_affineTime (h.lt j) ▸ mem_image_of_mem _ (endTime_mem_Icc b)))
        (h.subset j' (image_affineTime (h.lt j') ▸ mem_image_of_mem _ (endTime_mem_Icc b')))
        (by rw [← h.map j _ (endTime_mem_Icc b), ← h.map j' _ (endTime_mem_Icc b'), hpr])
      have h1 := (hU.2.2.2 (σ (j, b)) (g j (endTime b)) (g j' (endTime b'))
        (endFrame e (j, b)).proj.2 hpr).1 (hσ (j, b))
      have h2 : (endFrame e (j', b')).proj = (g j' (endTime b'), (endFrame e (j, b)).proj.2) :=
        Prod.ext rfl (congrArg η ht).symm
      exact hσu (j', b') _ (mem_of_eq_of_mem h2 h1)
    · obtain ⟨x, rfl⟩ := hRe _ p hp hpb
      exact ⟨σ x, hRs _ x, hσ x⟩
  · rintro ⟨σ, ⟨h1, h2⟩, rfl⟩
    refine ⟨hR σ, hRv σ, fun k p hp => ⟨?_, fun hk => ?_⟩, fun k x y t hxy => ?_⟩
    · rintro ⟨-, x, rfl, rfl⟩
      exact h1 x.1 x.2 hp
    · obtain ⟨x, rfl⟩ := hRe σ p
        ((hj.mem_carrier_iff_of_frames_eq_preimage (hR σ)).2 (W.states_subset hk).1)
        (hj.mem_boundary _ hp)
      exact ⟨hb x, x, rfl,
        (W.existsUnique_states (W.states_subset hk).1 hp).unique (h1 x.1 x.2 hp) hk⟩
    · have key : ∀ x y : S₀, pr x = pr y → (x, t) ∈ (RiseArcs.riseWeb hg hsep σ).states k →
          (y, t) ∈ (RiseArcs.riseWeb hg hsep σ).states k := by
        intro x y hxy hx
        have hxc := FramedWeb.states_subset _ hx
        obtain ⟨-, z, hz, rfl⟩ := hx
        have hyb : y ∈ (𝓡∂ 2).boundary S₀ := by
          rw [hj.mem_boundary_iff, ← hxy, ← hj.mem_boundary_iff]
          exact hxc.2
        obtain ⟨z', hz'⟩ := hRe σ (y, t)
          ((hj.mem_carrier_iff_of_frames_eq_preimage (hR σ)).2 (by
            have := (hj.mem_carrier_iff_of_frames_eq_preimage (hR σ)).1 hxc.1
            rwa [Prod.map_apply, hxy] at this)) hyb
        refine ⟨hyb, z', hz', (h2 _ _ _ _ ?_)⟩
        exact (congrArg (fun p => pr p.1) hz').trans
          (hxy.symm.trans (congrArg (fun p => pr p.1) hz).symm)
      exact ⟨key x y hxy, key y x hxy.symm⟩

end IsPieces

end FurtherTheorems.QuantumTraceNaturality
