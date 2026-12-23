import Canon.Bridge.Proofs.GilmerMasbaum.LineOrientation
import Canon.Bridge.Proofs.Surface.CutSystem.Transport.Basic
import Canon.Bridge.Proofs.Surface.CutSystem.Vertices
import Canon.Lemmas.Links2.Proofs.Manifold.SideCollar
import Canon.Lemmas.Links2.Proofs.Manifold3.BoundingDiscs
import Canon.Lemmas.Links2.Proofs.Surface.NonseparatingCurve
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LayeredSetting
import Canon.Published2.Heegaard.StandardSplitting

/-!
# Settings of layered links

A setting of layered links in the proofs is a closed surface in space with a collar, a side, a
maximal cut system of curves that bound disjoint discs in the side, and a dual one of curves that
bound disjoint discs outside.  These are the official standard Heegaard splittings of space: that
the surface has as many handles as there are curves is a theorem, not a part of the data.

## Main results

* `Published2.Links.LayeredSetting.isStandardSplitting`: a setting gives a standard splitting.
* `Published2.Links.LayeredSetting.equiv`: every standard splitting comes from exactly one setting.
-/

open Function Set
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.LayeredSetting

open Links.Surface (onCircle onCircle_exp range_onCircle contMDiff_onCircle injective_onCircle)

section Curves

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Two curves with a parameter of period one are transverse exactly when they are transverse in the
official sense as curves on the circle. -/
theorem isTransverse_iff (γ δ : Canon.SimpleClosedCurve (𝓡 2) F) :
    γ.IsTransverse δ ↔ Manifold.Transverse (𝓡 1) (𝓡 1) (𝓡 2) (onCircle γ) (onCircle δ) := by
  rw [NonseparatingCurve.transverse_iff ((contMDiff_onCircle γ).mdifferentiable (by simp))
    ((contMDiff_onCircle δ).mdifferentiable (by simp)) (onCircle_exp γ) (onCircle_exp δ)]
  exact forall₃_congr fun s t _ => ⟨fun h v w hv hw => hv ▸ hw ▸ h, fun h => h _ _ rfl rfl⟩

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- Two systems of curves are dual in the sense of the proofs exactly when they are geometrically
dual in the official sense. -/
theorem isGeometricallyDual_iff {n : ℕ} (x y : Fin n → Canon.SimpleClosedCurve (𝓡 2) F) :
    Heegaard.IsGeometricallyDual (𝓡 2) (fun i => onCircle (x i)) (fun i => onCircle (y i)) ↔
      (∀ i, (x i).MeetsOnce (y i)) ∧ ∀ i j, i ≠ j → Disjoint (x i).range (y j).range := by
  have hs (γ : Canon.SimpleClosedCurve (𝓡 2) F) :
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (onCircle γ) :=
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) (contMDiff_onCircle γ)
      (injective_onCircle γ) (NonseparatingCurve.injective_mfderiv_onCircle γ)
  simp only [Canon.SimpleClosedCurve.MeetsOnce, isTransverse_iff, ncard_eq_one,
    singleton_iff_unique_mem, ← range_onCircle]
  exact ⟨fun h => ⟨fun i => ⟨h.transverse i, h.existsUnique_mem i⟩, h.disjoint⟩,
    fun h => ⟨fun i => hs _, fun i => hs _, h.2, fun i => (h.1 i).2, fun i => (h.1 i).1⟩⟩

end Curves

variable {g : ℕ}

/-- The points of a curve, placed in space by a collar, do not depend on the kind of parameter. -/
theorem range_collar {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    (C : F × ℝ → EuclideanSpace ℝ (Fin 3)) (γ : Canon.SimpleClosedCurve (𝓡 2) F) :
    (range fun z => C (onCircle γ z, 0)) = (fun p => C (p, 0)) '' γ.range := by
  rw [← range_onCircle, ← range_comp]
  rfl

/-- Every setting of layered links is a standard splitting in the official sense. -/
theorem isStandardSplitting (s : Canon.LayeredSetting g) :
    Heegaard.IsStandardSplitting g (.ofOther s.surface.orientation) s.collar.toFun s.lowSide
      (fun i => onCircle (s.low.curve i)) fun i => onCircle (s.high.curve i) := by
  have := s.connectedSpace
  refine ⟨s.low.isOfType_of_cutVertex s.surface.orientation,
    Manifold.isSideCollar_iff.1 s.isSideCollar, ?_,
    (isGeometricallyDual_iff _ _).2 ⟨s.meetsOnce, s.disjoint⟩, ?_, ?_⟩
  · rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_prod,
      GilmerMasbaum.toOther_lineOrientation, Manifold.Orientation.toOther_euclidean]
    exact s.preservesOrientation
  · simp only [range_collar]
    exact BoundingDiscs.boundDisjointDiscsIn_iff.1 s.boundDisjointDiscsIn_low
  · simp only [range_collar]
    exact BoundingDiscs.boundDisjointDiscsIn_iff.1 s.boundDisjointDiscsIn_high

section Converse

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A smoothly embedded circle is recovered from its curve with period one. -/
theorem onCircle_ofCircle {f : Circle → F} (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f) :
    onCircle (Canon.SimpleClosedCurve.ofCircle f hf) = f := funext fun z => by
  obtain ⟨t, rfl⟩ := NonseparatingCurve.exists_exp_eq z
  exact onCircle_exp _ t

/-- On a closed oriented surface of genus `g`, disjoint curves `x i` for `i < g` that have dual
curves form a maximal cut system. -/
def cutVertex (o : Canon.ManifoldOrientation (𝓡 2) F) (hF : Surface.IsOfType F g 0 0)
    (x y : Fin g → Canon.SimpleClosedCurve (𝓡 2) F)
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range) (hxy : ∀ i, (x i).MeetsOnce (y i))
    (hd : ∀ i j, i ≠ j → Disjoint (x i).range (y j).range) : Canon.CutVertex g F :=
  have := hF.t2Space
  have := hF.compactSpace
  have := hF.connectedSpace
  have ht (i j) : (x i).IsTransverse (y j) := by
    rcases eq_or_ne i j with rfl | hij
    exacts [(hxy i).1, Canon.SimpleClosedCurve.isTransverse_of_disjoint (hd i j hij)]
  have hcut : Canon.IsCutSystem x := Canon.isCutSystem_of_triangular o hx (fun _ => 0)
    (fun i j _ => ht i j) (fun i j _ => Canon.finite_inter_range o (ht i j))
    (fun i => by rw [(hxy i).2]; exact odd_one)
    fun i j hij _ => by simp [(hd i j hij).inter_eq]
  { curve := x
    isCutSystem := hcut
    maximal := by
      obtain ⟨h⟩ := hF.nonempty_homeomorph_standardCollar
      exact hcut.not_isPreconnected_compl_sdiff (S := { carrier := F, orientation := o })
        ((Canon.StandardSurface.hasEulerChar_surface g).of_homeomorph h) }

end Converse

/-- The official standard splittings of genus `g` by a closed oriented surface `S`. -/
def Splitting (g : ℕ) (S : Canon.ClosedOrientedManifold 2) : Type :=
  {t : (S.carrier × ℝ → EuclideanSpace ℝ (Fin 3)) × Set (EuclideanSpace ℝ (Fin 3)) ×
      (Fin g → Circle → S.carrier) × (Fin g → Circle → S.carrier) //
    Heegaard.IsStandardSplitting g (.ofOther S.orientation) t.1 t.2.1 t.2.2.1 t.2.2.2}

/-- Curves that bound disjoint discs are disjoint. -/
theorem disjoint_range {S : Type*} {C : S × ℝ → EuclideanSpace ℝ (Fin 3)}
    {V : Set (EuclideanSpace ℝ (Fin 3))} {α : Fin g → Circle → S}
    (h : Published2.BoundingDiscs.BoundDisjointDiscsIn V fun i => range fun z => C (α i z, 0)) :
    Pairwise fun i j => Disjoint (range (α i)) (range (α j)) := by
  obtain ⟨D, hD, hdisj⟩ := h
  have hsub (i) (z) : C (α i z, 0) ∈ D i := by
    obtain ⟨f, -, -, -, hf, hC⟩ := (hD i).1
    rw [← hf]
    exact image_mono Metric.sphere_subset_closedBall (hC ▸ mem_range_self z)
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  exact disjoint_left.1 (hdisj hij) (hsub i z) (hw ▸ hsub j w)

/-- The setting of layered links given by an official standard splitting. -/
def ofSplitting {S : Canon.ClosedOrientedManifold 2} (t : Splitting g S) : Canon.LayeredSetting g :=
  have h := t.2
  have hdual := h.isGeometricallyDual
  let x (i : Fin g) := Canon.SimpleClosedCurve.ofCircle _ (hdual.isSmoothEmbedding_left i)
  let y (i : Fin g) := Canon.SimpleClosedCurve.ofCircle _ (hdual.isSmoothEmbedding_right i)
  have hx (i) : onCircle (x i) = t.1.2.2.1 i := onCircle_ofCircle _
  have hy (i) : onCircle (y i) = t.1.2.2.2 i := onCircle_ofCircle _
  have hxr (i) : (x i).range = range (t.1.2.2.1 i) := by rw [← range_onCircle, hx]
  have hyr (i) : (y i).range = range (t.1.2.2.2 i) := by rw [← range_onCircle, hy]
  have hxy : (∀ i, (x i).MeetsOnce (y i)) ∧ ∀ i j, i ≠ j → Disjoint (x i).range (y j).range :=
    (isGeometricallyDual_iff x y).1 (by simpa only [hx, hy] using hdual)
  have hdx : Pairwise fun i j => Disjoint (x i).range (x j).range := by
    simpa only [hxr] using disjoint_range h.boundDisjointDiscsIn
  have hdy : Pairwise fun i j => Disjoint (y i).range (y j).range := by
    simpa only [hyr] using disjoint_range h.boundDisjointDiscsIn_compl
  { surface := S
    connectedSpace := h.isOfType.connectedSpace
    collar := ⟨t.1.1, h.isBicollarBounding.1, h.isBicollarBounding.2.1⟩
    preservesOrientation := by
      have := h.preserves
      rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_prod,
        GilmerMasbaum.toOther_lineOrientation, Manifold.Orientation.toOther_euclidean] at this
      exact this
    lowSide := t.1.2.1
    isSideCollar := Manifold.isSideCollar_iff.2 h.isBicollarBounding
    low := cutVertex S.orientation h.isOfType x y hdx hxy.1 hxy.2
    high := cutVertex S.orientation h.isOfType y x hdy (fun i => (hxy.1 i).symm)
      fun i j hij => (hxy.2 j i hij.symm).symm
    boundDisjointDiscsIn_low := BoundingDiscs.boundDisjointDiscsIn_iff.2 <| by
      have hC (i) := (range_collar t.1.1 (x i)).symm.trans (by rw [hx])
      exact (funext hC : (fun i => (fun p => t.1.1 (p, 0)) '' (x i).range) = _) ▸
        h.boundDisjointDiscsIn
    boundDisjointDiscsIn_high := BoundingDiscs.boundDisjointDiscsIn_iff.2 <| by
      have hC (i) := (range_collar t.1.1 (y i)).symm.trans (by rw [hy])
      exact (funext hC : (fun i => (fun p => t.1.1 (p, 0)) '' (y i).range) = _) ▸
        h.boundDisjointDiscsIn_compl
    meetsOnce := hxy.1
    disjoint := hxy.2 }

/-- The settings of layered links are the official standard splittings, in each genus `g`. -/
def equiv (g : ℕ) : Canon.LayeredSetting g ≃ Σ S, Splitting g S where
  toFun s := ⟨s.surface, (s.collar.toFun, s.lowSide, fun i => onCircle (s.low.curve i),
    fun i => onCircle (s.high.curve i)), isStandardSplitting s⟩
  invFun t := ofSplitting t.2
  left_inv s := by
    have h (γ : Canon.SimpleClosedCurve (𝓡 2) s.surface.carrier) (hγ) :
        Canon.SimpleClosedCurve.ofCircle (onCircle γ) hγ = γ :=
      Canon.SimpleClosedCurve.ext_toFun (funext (onCircle_exp γ))
    obtain ⟨S, hS, c, hc, V, hV, ⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, h1, h2, h3, h4⟩ := s
    simp only [ofSplitting, cutVertex, h]
  right_inv := by
    rintro ⟨S, ⟨C, V, α, β⟩, h⟩
    exact Sigma.ext rfl <| heq_of_eq <| Subtype.ext <| Prod.ext rfl <| Prod.ext rfl <| Prod.ext
      (funext fun i => onCircle_ofCircle (h.isGeometricallyDual.isSmoothEmbedding_left i))
      (funext fun i => onCircle_ofCircle (h.isGeometricallyDual.isSmoothEmbedding_right i))

end Published2.Links.LayeredSetting

end
