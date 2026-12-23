/-
Analytic data for the knot of a link on a diagram of the link with tubes.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedKnotSides
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceIdentification
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesOfDiagrams
import Canon.Lemmas.HeegaardFloer.AnalyticOverDiagram
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.ArcPlaced

/-!
# Analytic data on diagrams with tubes

A link with at least two components has its knot on a diagram with analytic data whose circles are
those of a given diagram of the link: all components are joined by tubes.

## Main results

* `FurtherNotions.KnotFloer.exists_analyticDiagram_of_isKnotDiagramOf`: analytic data over the doubly
  pointed diagrams of a knot.
* `FurtherNotions.KnotFloer.IsTubed.diffeomorph`: the new surface may be changed by a diffeomorphism.
* `FurtherNotions.KnotFloer.IsKnotification.exists_analyticDiagram`: the diagram of the knot of a link.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

open FloerAnalysis FloerAnalysis.Link HeegaardFloer

/-- **Analytic data** exist over every doubly pointed diagram of a knot. -/
theorem exists_analyticDiagram_of_isKnotDiagramOf {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : PointedDiagram} (hk : E.k = 1)
    {x : E.Surface} {K : Knot.Link (𝓡 3) Y 1} (hE : E.IsKnotDiagramOf o (fun _ => x) K) :
    ∃ (D : AnalyticDiagram o) (_ : 0 < D.genus + 1 - 1)
      (g : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface), IsOrientationPreservingOn g univ ∧
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
        (fun _ => D.inclusion (g x)) K ∧
      (∀ i, g (E.w i) = D.basepoint) ∧
      (range fun i => range (D.lower i)) = (range fun i => range (g ∘ E.lower i)) ∧
      (range fun i => range (D.upper i)) = range fun i => range (g ∘ E.upper i) := by
  obtain ⟨H₁, H₂, ι, h, hK⟩ := hE
  have key : ∀ {g k : ℕ}, k = 1 → ∀ {α β : Fin (g + k - 1) → Circle → Y} {w : Fin k → Y} {z : Y},
      IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι →
      Manifold3.IsKnotDiagram g k H₁ H₂ α β w (fun _ => z) K →
        ∃ (D : AnalyticDiagram o) (h : D.genus + 1 - 1 = g + k - 1), D.lowerBody = H₁ ∧
          Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
            (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
            (fun _ => D.inclusion D.basepoint) (fun _ => z) K ∧
          (∀ i, D.inclusion D.basepoint = w i) ∧
          (∀ i, D.inclusion ∘ D.lower i = α (Fin.cast h i)) ∧
            ∀ i, D.inclusion ∘ D.upper i = β (Fin.cast h i) := by
    rintro g _ rfl α β w z h hK
    obtain ⟨p, rfl⟩ : ∃ p, w = fun _ => p :=
      ⟨w 0, funext fun i => congrArg w (Subsingleton.elim i 0)⟩
    obtain ⟨D, rfl, rfl, hαβ, rfl⟩ := h.exists_analyticDiagram
    obtain ⟨rfl, hαβ⟩ := Sigma.mk.inj hαβ
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hαβ)
    exact ⟨D, rfl, rfl, hK, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨D, hg, rfl, hK', hw, hα, hβ⟩ := key hk h hK
  let M : Canon.ClosedOrientedManifold 3 := ⟨Y, o.toOther⟩
  have : ConnectedSpace M.carrier := ‹ConnectedSpace Y›
  have hd : D.genus + 1 - 1 = E.d := hg.trans E.genus_add_k_sub_one
  have hD := D.isDiagram.complexStructure
  obtain ⟨g, hgo, hι⟩ := exists_identification_of_isSide (M := M)
    (BP.isSide_interior_fst hD.isHeegaardSplitting hD.contMDiff hD.isEmbedding hD.injective_mfderiv
      hD.range_eq) (MOV.isPlaced_of_isComplexHeegaardDiagram (M := M) h)
    (MOV.isPlaced_of_isComplexHeegaardDiagram (M := M)
      (D := AnalyticBridge.pointed D (hd ▸ E.d_pos)) D.isDiagram)
  have hinj := hD.isEmbedding.injective
  have hrange : ∀ {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface}
      {γ' : Fin E.d → Circle → E.Surface}, (∀ i, D.inclusion ∘ γ i = ι ∘ γ' (Fin.cast hd i)) →
        (range fun i => range (γ i)) = range fun i => range (g ∘ γ' i) := fun {γ γ'} hγ => by
    rw [← (finCongr hd).surjective.range_comp fun i => range (g ∘ γ' i)]
    exact congrArg range (funext fun i => congrArg range (funext fun u =>
      hinj ((congrFun (hγ i) u).trans (hι _).symm)))
  refine ⟨D, hd ▸ E.d_pos, g, hgo, ?_, fun i => hinj ((hι _).trans (hw i).symm), hrange hα,
    hrange hβ⟩
  rwa [show D.inclusion (g x) = ι x from hι x]

/-- The surface with the tube may be changed by a diffeomorphism. -/
theorem IsTube.diffeomorph {S S' T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [TopologicalSpace T] [ChartedSpace ℂ T]
    {f : OpenPartialHomeomorph S S'} {b : Bool → ℂ → S} {ν : ℝ × Circle → S'} (h : IsTube f b ν)
    (g : S' ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (hg : IsOrientationPreservingOn g univ) :
    IsTube (f.transHomeomorph g.toHomeomorph) b (g ∘ ν) where
  source_eq := h.source_eq
  target_eq := by
    rw [OpenPartialHomeomorph.transHomeomorph_target, h.target_eq, preimage_compl,
      ← g.toHomeomorph.image_eq_preimage_symm, ← range_comp]
    rfl
  contMDiffOn := g.contMDiff.comp_contMDiffOn h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm.comp g.symm.contMDiff.contMDiffOn fun _ hp => hp
  isOrientationPreservingOn p hp := by
    have hf := (h.contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt
      (f.open_source.mem_nhds hp)
    have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ f) p =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f p)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p) :=
      mfderiv_comp p (g.mdifferentiable (by simp) _) hf
    refine lt_of_lt_of_eq (mul_pos (hg (f p) trivial) (h.isOrientationPreservingOn p hp))
      ((LinearMap.det_comp (M := ℂ) (A := ℝ) _ _).symm.trans ?_)
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L.det) hcomp.symm
  contMDiffOn_disc := h.contMDiffOn_disc
  bijective_mfderiv_disc := h.bijective_mfderiv_disc
  injOn_disc := h.injOn_disc
  disjoint_disc := h.disjoint_disc
  contMDiffOn_tube := g.contMDiff.comp_contMDiffOn h.contMDiffOn_tube
  injOn_tube := g.injective.comp_injOn h.injOn_tube
  apply_disc t ht u := ⟨congrArg g (h.apply_disc t ht u).1, congrArg g (h.apply_disc t ht u).2⟩

/-- The diagram with the tube may be changed by a diffeomorphism, and its circles may be numbered
again. -/
theorem IsTubed.diffeomorph {D E E' : PointedDiagram} {z : Set D.Surface} {y : Set E.Surface}
    (h : IsTubed D z E y) (g : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface)
    (hg : IsOrientationPreservingOn g univ) (hw : range E'.w = g '' range E.w)
    (hl : (range fun i => range (E'.lower i)) = range fun i => range (g ∘ E.lower i))
    (hu : (range fun i => range (E'.upper i)) = range fun i => range (g ∘ E.upper i)) :
    IsTubed D z E' (g '' y) := by
  obtain ⟨f, b, ν, hf, hbw, hbz, hdisj, hfl, hfu, hfw, hfz⟩ := h
  have hcomp : ∀ {n m : ℕ} {γ : Fin n → Circle → E.Surface} {γ' : Fin m → Circle → D.Surface},
      (range fun i => range (γ i)) = (range fun i => range (f ∘ γ' i)) →
        (range fun i => range (g ∘ γ i)) = range fun i => range ((g ∘ f) ∘ γ' i) := fun h => by
    simpa only [← range_comp, comp_def] using congrArg (image (image g)) h
  exact ⟨_, b, _, hf.diffeomorph g hg, hbw, hbz, hdisj, hl.trans (hcomp hfl), hu.trans (hcomp hfu),
    by rw [hw, hfw, image_image]; rfl, by rw [hfz, image_image]; rfl⟩

/-- **The diagram of the knot of a link.**  For a link with at least two components it has analytic
data, and it is the given diagram of the link with tubes. -/
theorem IsKnotification.exists_analyticDiagram {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace X]
    [ConnectedSpace X] {o : Manifold.Orientation (𝓡 3) X} {l : ℕ} {L : Knot.Link (𝓡 3) X (l + 2)}
    {o' : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1}
    (h : IsKnotification o' K' o L) {P : LinkPointed (l + 2)} (hP : P.IsDiagramOfLink o L id) :
    ∃ (_ : CompactSpace Y) (D : AnalyticDiagram o') (hd : 0 < D.genus + 1 - 1) (z : D.Surface),
      ConnectedSpace Y ∧
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
        (fun _ => D.inclusion z) K' ∧
      IsTubedChain ⟨P.D, range P.z⟩ ⟨AnalyticBridge.pointed D hd, {z}⟩ := by
  obtain ⟨hc, E, y, V, e, hcc, hk, hchain, hplaced⟩ := h.exists_isArcPlaced hP
  let N : Canon.ClosedOrientedManifold 3 := ⟨Y, o'.toOther⟩
  have : ConnectedSpace N.carrier := hcc
  obtain ⟨-, x, rfl, hx⟩ := BP.IsArcPlaced.exists_isKnotDiagramOf (M := N) hplaced hk
  obtain ⟨D, hd, g, hg, hK, hw, hl, hu⟩ := exists_analyticDiagram_of_isKnotDiagramOf hk hx
  refine ⟨hc, D, hd, g x, hcc, hK, ?_⟩
  rcases hchain.cases_tail with heq | ⟨Q, hQ, hstep⟩
  · have := P.k_eq
    have h' : E.k = P.D.k := congrArg (fun Q : (D : PointedDiagram) × Set D.Surface => Q.1.k) heq
    omega
  · refine hQ.tail ?_
    have := hstep.diffeomorph (E' := AnalyticBridge.pointed D hd) g hg ?_ hl hu
    · rwa [image_singleton] at this
    · have : Nonempty (Fin E.k) := ⟨⟨0, by omega⟩⟩
      rw [← range_comp, show g ∘ E.w = fun _ => D.basepoint from funext hw]
      exact (range_const (ι := Fin 1)).trans (range_const (ι := Fin E.k)).symm

end FurtherNotions.KnotFloer
