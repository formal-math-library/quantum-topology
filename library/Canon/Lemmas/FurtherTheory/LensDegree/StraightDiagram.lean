/-
Diagrams of genus one with two straight circles.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FurtherTheory.LensDegree.PlaneCollar
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.CLS.CrossingFamilies
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Canon.Lemmas.Manifold3.PointedEquator
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# Diagrams of genus one with straight circles

Two straight circles of different slopes on a Heegaard torus with a collar over the plane are in
general position.  If they form a Heegaard diagram then with any basepoint off them and analytic
data they are a diagram whose surface is the torus of two angles.

## Main definitions

* `FloerAnalysis.LensDiagram.IsStraight γ u`: the circle `γ` of the torus has constant velocity `u`.
* `FloerAnalysis.LensDiagram.IsPlaneCollar.straightDiagram`: the diagram with analytic data.
-/

open scoped Manifold Real ContDiff Topology
open Set Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.LensDiagram

/-- The circle `γ` of the torus of two angles has constant velocity `u`. -/
def IsStraight (γ : Circle → AngleTorus) (u : ℂ) : Prop :=
  ∃ w : ℂ, ∀ θ : ℝ, γ (Circle.exp θ) = AngleTorus.proj (w + θ • u)

namespace IsStraight

variable {γ : Circle → AngleTorus} {u : ℂ}

/-- Translates of two points of the plane over one point of the torus. -/
theorem proj_add {w w' : ℂ} (h : AngleTorus.proj w = AngleTorus.proj w') (x : ℂ) :
    AngleTorus.proj (w + x) = AngleTorus.proj (w' + x) := by
  have h1 : Circle.exp w.re = Circle.exp w'.re := congrArg Prod.fst h
  have h2 : Circle.exp w.im = Circle.exp w'.im := congrArg Prod.snd h
  exact Prod.ext (by simp [AngleTorus.proj, AngleTorus.mk, Circle.exp_add, h1])
    (by simp [AngleTorus.proj, AngleTorus.mk, Circle.exp_add, h2])

/-- The circle from any point over a point of it. -/
theorem apply_mul_exp (h : IsStraight γ u) {s : Circle} {w : ℂ} (hw : γ s = AngleTorus.proj w)
    (θ : ℝ) : γ (s * Circle.exp θ) = AngleTorus.proj (w + θ • u) := by
  obtain ⟨w₀, h₀⟩ := h
  obtain ⟨x, rfl⟩ := Circle.exp_surjective s
  rw [← Circle.exp_add, h₀, add_smul, ← add_assoc]
  exact proj_add ((h₀ x).symm.trans hw) _

/-- The velocity. -/
theorem velocity_eq (h : IsStraight γ u) (s : Circle) : velocity γ s = u := by
  refine AngleTorus.deriv_chartAt_of_eq_proj
    (fun θ => h.apply_mul_exp (proj_angles (γ s)).symm θ) ?_
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (angles (γ s))

/-- The circle is smooth. -/
theorem contMDiff (h : IsStraight γ u) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => γ (Circle.exp θ) := by
  obtain ⟨w, hw⟩ := h
  exact AngleTorus.contMDiff_of_eq_proj hw
    (contDiff_const.add (contDiff_id.smul contDiff_const))

/-- The circle is continuous. -/
theorem continuous (h : IsStraight γ u) : Continuous γ :=
  CurveFamily.isQuotientMap_exp.continuous_iff.2 h.contMDiff.continuous

variable {α β : Fin 1 → Circle → AngleTorus} {v : ℂ}

/-- A simple straight circle as a family. -/
theorem isCurveFamily (h : ∀ i, IsStraight (α i) u) (hi : ∀ i, Injective (α i)) (hu : u ≠ 0) :
    CurveFamily.IsCurveFamily α where
  injective := hi
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  contMDiff i := (h i).contMDiff.of_le (by simp)
  velocity_ne_zero i s := by rwa [(h i).velocity_eq]

/-- Straight circles of different slopes cross. -/
theorem crosses (hα : ∀ i, IsStraight (α i) u) (hβ : ∀ i, IsStraight (β i) v)
    (huv : u.re * v.im - u.im * v.re ≠ 0) : CurveFamily.Crosses α β := fun i j s t _ => by
  rw [(hα i).velocity_eq, (hβ j).velocity_eq]
  simpa [sub_eq_add_neg] using huv

end IsStraight

/-- Crossing charts are carried along embeddings. -/
private theorem exists_isCrossingChart_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsEmbedding f) {S A B : Set X} {p : X}
    {c : OpenPartialHomeomorph S ℂ} (hc : Manifold3.IsCrossingChart S A B p c) :
    ∃ c' : OpenPartialHomeomorph (f '' S) ℂ,
      Manifold3.IsCrossingChart (f '' S) (f '' A) (f '' B) (f p) c' := by
  refine ⟨(hf.homeomorphImage S).symm.transOpenPartialHomeomorph c, hc.1, ?_, fun z hz => ?_⟩
  · change f (c.symm 0 : X) = f p
    rw [hc.2.1]
  · have h := hc.2.2 z hz
    change (f (c.symm z : X) ∈ f '' A ↔ z.im = 0) ∧ (f (c.symm z : X) ∈ f '' B ↔ z.re = 0)
    rw [hf.injective.mem_set_image, hf.injective.mem_set_image]
    exact h

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {K : EuclideanSpace ℝ (Fin 3) → M} {α β : Fin 1 → Circle → AngleTorus} {u v : ℂ}
  {z : AngleTorus}

namespace IsPlaneCollar

/-- A diagram of two straight circles with a basepoint off them has the torus of two angles as a
complex structure. -/
theorem isComplexHeegaardDiagram (h : IsPlaneCollar o H₁ H₂ K) (hα : ∀ i, IsStraight (α i) u)
    (hβ : ∀ i, IsStraight (β i) v) (hαi : ∀ i, Injective (α i)) (hβi : ∀ i, Injective (β i))
    (huv : u.re * v.im - u.im * v.re ≠ 0)
    (hd : Manifold3.IsHeegaardDiagram 1 H₁ H₂ (fun i => inclusion K ∘ α i)
      fun i => inclusion K ∘ β i) (hz : z ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β) :
    IsComplexHeegaardDiagram o 1 1 H₁ H₂ (fun i => inclusion K ∘ α i)
      (fun i => inclusion K ∘ β i) (fun _ => inclusion K z) (inclusion K) := by
  have hS := h.isSurfaceComplexStructure
  have hu : u ≠ 0 := fun hu => huv (by simp [hu])
  have hv : v ≠ 0 := fun hv => huv (by simp [hv])
  have hemb : ∀ {γ : Circle → AngleTorus} {w : ℂ}, IsStraight γ w → Injective γ → w ≠ 0 →
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (inclusion K ∘ γ) := fun hγ hi hw =>
    SmoothEmbedding.isSmoothEmbedding_comp_circle hS.contMDiff hS.injective_mfderiv
      (fun _ => rfl) (hS.isEmbedding.injective.comp hi) hγ.contMDiff
      fun s => hw ∘ (hγ.velocity_eq s).symm.trans
  have himg : ∀ γ : Fin 1 → Circle → AngleTorus, inclusion K '' Manifold3.circleSet γ =
      Manifold3.circleSet fun i => inclusion K ∘ γ i := fun γ => by
    ext p
    simp [Manifold3.mem_circleSet]
  refine ⟨Manifold3.isPointedHeegaardDiagram_one_iff.2 ⟨hd, fun p hp => ?_, ?_⟩, hS,
    fun i => hemb (hα i) (hαi i) hu, fun i => hemb (hβ i) (hβi i) hv, fun i j s t e => ?_⟩
  · rw [← himg, ← himg, ← image_inter hS.isEmbedding.injective] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨c, hc⟩ := MOV.exists_isCrossingChart_of_crosses (IsStraight.isCurveFamily hα hαi hu)
      (IsStraight.isCurveFamily hβ hβi hv) (IsStraight.crosses hα hβ huv) hq
    rw [← himg, ← himg, ← hS.range_eq, ← image_univ]
    exact exists_isCrossingChart_image hS.isEmbedding hc
  · rw [← himg, ← himg, ← image_union]
    exact ⟨hS.range_eq ▸ mem_range_self z,
      fun hz' => hz (hS.isEmbedding.injective.mem_set_image.1 hz')⟩
  · have e' : α i s = β j t := hS.isEmbedding.injective e
    exact h.exists_isHeegaardCrossing (hα i).continuous (hαi i) (hβ j).continuous (hβi j)
      (fun θ => (hα i).apply_mul_exp (proj_angles (α i s)).symm θ)
      (fun θ => (hβ j).apply_mul_exp (by rw [← e', proj_angles]) θ) huv

/-- Marked points with the basepoint among them, an open set and a metric for nearly symmetric
structures. -/
theorem exists_data (hα : ∀ i, IsStraight (α i) u) (hβ : ∀ i, IsStraight (β i) v)
    (hαi : ∀ i, Injective (α i)) (hβi : ∀ i, Injective (β i))
    (huv : u.re * v.im - u.im * v.re ≠ 0)
    (hz : z ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β) :
    ∃ (B : Set AngleTorus) (V : Set (SymmetricProductSpace AngleTorus 1))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p),
      {z} ⊆ B ∧ MeetsEveryRegion (range ∘ α) (range ∘ β) B ∧
        Disjoint (closure V) (torus (range ∘ α) ∪ torus (range ∘ β)) ∧
        ∃ J, IsNearlySymmetric (range ∘ α) (range ∘ β) B V g J := by
  refine Diag.exists_analyticData
    (IsStraight.isCurveFamily hα hαi fun hu => huv (by simp [hu]))
    (IsStraight.isCurveFamily hβ hβi fun hv => huv (by simp [hv])) (IsStraight.crosses hα hβ huv)
    (finite_singleton _) (disjoint_singleton_left.2 fun h => hz ?_)
  rwa [iUnion_union_distrib] at h

/-- The diagram of two straight circles on the torus of two angles with analytic data. -/
def straightDiagram (h : IsPlaneCollar o H₁ H₂ K) (hα : ∀ i, IsStraight (α i) u)
    (hβ : ∀ i, IsStraight (β i) v) (hαi : ∀ i, Injective (α i)) (hβi : ∀ i, Injective (β i))
    (huv : u.re * v.im - u.im * v.re ≠ 0)
    (hd : Manifold3.IsHeegaardDiagram 1 H₁ H₂ (fun i => inclusion K ∘ α i)
      fun i => inclusion K ∘ β i) (hz : z ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β) :
    AnalyticDiagram o where
  genus := 1
  lowerBody := H₁
  upperBody := H₂
  Surface := AngleTorus
  nonemptySurface := ⟨z⟩
  inclusion := inclusion K
  lower := α
  upper := β
  basepoint := z
  isDiagram := h.isComplexHeegaardDiagram hα hβ hαi hβi huv hd hz
  sphere_eq_const _ _ hu hv huv _ := TorusSphereMaps.sphere_eq_const hu hv huv
  marked := (exists_data hα hβ hαi hβi huv hz).choose
  nearDiagonal := (exists_data hα hβ hαi hβi huv hz).choose_spec.choose
  metric := (exists_data hα hβ hαi hβi huv hz).choose_spec.choose_spec.choose
  exists_isNearlySymmetric :=
    (exists_data hα hβ hαi hβi huv hz).choose_spec.choose_spec.choose_spec.2.2.2
  meetsEveryRegion := (exists_data hα hβ hαi hβi huv hz).choose_spec.choose_spec.choose_spec.2.1
  basepoint_mem_marked :=
    (exists_data hα hβ hαi hβi huv hz).choose_spec.choose_spec.choose_spec.1 rfl
  disjoint_closure := (exists_data hα hβ hαi hβi huv hz).choose_spec.choose_spec.choose_spec.2.2.1

end IsPlaneCollar

end FloerAnalysis.LensDiagram

end
