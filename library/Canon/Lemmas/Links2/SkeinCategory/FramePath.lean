import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Tracks
import Canon.Published2.SkeinCategory.FramedMotion

/-!
# Framed braids in the plane from paths of points with vectors

## Main results

* `Published2.Links.SkeinCategory.framedMotion`: the framed braid of such paths.
* `Published2.Links.SkeinCategory.figure_diagram_framedMotion`: its diagram consists of the strands
  of the paths.
-/

open Bundle CategoryTheory MonoidalCategory RibbonGraphB Set TopologicalSpace
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace Published2.Links.SkeinCategory

open Published2.SkeinCategory

variable {n : ℕ} {x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)}

/-- Moving framed points of the plane, as a framed braid in the surface `ℝ²`. -/
def framedMotion (hx : IsFramePath x) : FramedMotion (⊤ : Opens (ℝ × ℝ)) n where
  point i t := ⟨(x i t).1, (x i t).2⟩
  contMDiff_point i := contMDiff_tangent_plane_iff.2 ⟨(hx.contDiff i).fst, (hx.contDiff i).snd⟩
  proj_mem _ _ _ := Opens.mem_top _
  proj_injective t ht := hx.injective t ht
  framing_ne_zero i t ht := hx.snd_ne_zero t ht i
  eventually_eq_start i := ((hx.bottom i).filter_mono nhdsWithin_le_nhds).mono fun t ht => by
    rw [ht]
  eventually_eq_end i := ((hx.top i).filter_mono nhdsWithin_le_nhds).mono fun t ht => by
    rw [ht]

variable {C : Type u} [Category.{v} C] (a : Fin n → C)

/-- The strand of one moving framed point: its points, and the positive multiples of its velocity
and framing. -/
theorem fst_frameStrand {u : ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hu : ContDiff ℝ ∞ u) (X : C) :
    (frameStrand u X).1 = {z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ p > (0 : ℝ), ∃ q > (0 : ℝ), ∃ c : ℝ,
      z = (((u s).1, s), p • spaceDeriv (fun h => ((u h).1, h)) s 1,
        q • ((u s).2.1, (u s).2.2, (0 : ℝ)) + c • spaceDeriv (fun h => ((u h).1, h)) s 1, X)} := by
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun z : ℝ × (ℝ × ℝ) => planeFrame (u z.1) z.2 :=
    contDiff_uncurry_planeFrame.contMDiff.comp
      ((hu.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd)
  have hm : ∀ t, mapDeriv (planeFrame (u t)) (1 / 2, 1 / 2) (1, 0, 0) =
      ((u t).2.1, (u t).2.2, 0) := fun t => by
    rw [mapDeriv, mfderiv_planeFrame, liftPlane_apply]
    simp
  have hγ : (fun h => levelMap (fun t => planeFrame (u t)) id id (((1 / 2, 1 / 2) : ℝ × ℝ), h)) =
      fun h => ((u h).1, h) := funext fun h => Prod.ext (planeFrame_centre (u h)) rfl
  have hz : ∀ t y w : ℝ, spaceMapCLM (levelMap (fun t => planeFrame (u t)) id id)
      (((1 / 2, 1 / 2) : ℝ × ℝ), t) (y * 1, y * 0, w) =
        y • ((u t).2.1, (u t).2.2, (0 : ℝ)) + w • spaceDeriv (fun h => ((u h).1, h)) t 1 :=
    fun t y w => (spaceMapCLM_levelMap_apply hf contDiff_id _ t y w (1, 0)).trans
      (congrArg₂ (fun p q => y • p + w • q) (hm t) (congrArg (spaceDeriv · t 1) hγ))
  have hw : ∀ t w : ℝ, spaceMapCLM (levelMap (fun t => planeFrame (u t)) id id)
      (((1 / 2, 1 / 2) : ℝ × ℝ), t) (0, 0, w * outward true) =
        w • spaceDeriv (fun h => ((u h).1, h)) t 1 := fun t w => by
    simpa [outward] using hz t 0 w
  ext z
  constructor
  · rintro ⟨_, ⟨b, hb, t, ht, p, hp, q, hq, c, rfl⟩, rfl⟩
    obtain rfl := mem_singleton_iff.1 hb
    exact ⟨t, ht, p, hp, q, hq, c, Prod.ext (congrFun hγ t)
      (Prod.ext (hw t p) (Prod.ext (hz t q c) rfl))⟩
  · rintro ⟨t, ht, p, hp, q, hq, c, rfl⟩
    exact ⟨_, ⟨_, mem_singleton _, t, ht, p, hp, q, hq, c, rfl⟩, Prod.ext (congrFun hγ t)
      (Prod.ext (hw t p) (Prod.ext (hz t q c) rfl))⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The diagram of moving framed points of the plane consists of their strands. -/
theorem figure_diagram_framedMotion (hx : IsFramePath x) :
    ((framedMotion hx).diagram a fun _ => true).figure = ⨆ i, frameStrand (x i) (a i) := by
  have hp : ∀ p : ℝ, p * outward true = p := mul_one
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_iSup, iSup_eq_iUnion]
    ext z
    simp only [mem_iUnion, fst_frameStrand (hx.contDiff _)]
    refine exists_congr fun i => exists_congr fun s => and_congr_right fun _ =>
      exists_congr fun p => ?_
    show (_ ∧ ∃ q > 0, ∃ c, z = (_, (p * outward true) • _, _)) ↔ _
    rw [hp]
    rfl
  · rw [Prod.snd_iSup, (iSup_eq_bot.2 fun i => frameStrand_snd (x i) (a i) :
      ⨆ i, (frameStrand (x i) (a i)).2 = ⊥)]
    exact eq_empty_of_forall_notMem fun _ ⟨c, _⟩ => c.elim0

end Published2.Links.SkeinCategory

end
