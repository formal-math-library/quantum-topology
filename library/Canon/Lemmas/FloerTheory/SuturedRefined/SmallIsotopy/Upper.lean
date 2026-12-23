/-
Small isotopies of the upper circles keep the Spin^c structures of crossings.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.CircleSets
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Basic
import Canon.Lemmas.Sutured.GeneratorSpinc.Isotoped
import Canon.Lemmas.Sutured.Moves.Transport

/-!
# Small isotopies of the upper circles

Let the classes of crossings depend on the surface and the circles of a diagram alone.  Then
about the crossings of a tuple there are neighbourhoods so that, for every isotopy of the surface
and every diagram with the same surface and lower circles and the moved upper circles, crossings
whose tracks stay in the neighbourhoods have the structure of the tuple: such a diagram has the
curves of the diagram of the field pushed along the isotopy.

## Main results

* `FarFloer.Sutured.exists_nhds_isGeneratorSpinc_upper`: the neighbourhoods.
-/

open scoped Manifold ContDiff Topology
open Set Function Sutured

noncomputable section

namespace FarFloer.Sutured

namespace SmallIsotopy

/-- Two tuples without repetition with the same points give one point of the symmetric product. -/
theorem mk_eq_mk_of_range_eq {X : Type*} [TopologicalSpace X] {n : ℕ} {p q : Fin n → X}
    (hp : Injective p) (hq : Injective q) (h : range p = range q) :
    (SymmetricProductSpace.mk p : SymmetricProductSpace X n) = SymmetricProductSpace.mk q := by
  refine (SymmetricProductSpace.mk_eq_mk_iff p q).2 ⟨?_, ?_⟩
  · exact (Equiv.ofInjective q hq).trans
      ((Equiv.setCongr h.symm).trans (Equiv.ofInjective p hp).symm)
  · funext k
    simp [Equiv.apply_ofInjective_symm hp]

/-- A tuple of points on the circles of one family, one on each, lies on the torus of a family with
the same points in the manifold. -/
theorem mk_mem_torus {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Z] {m n : ℕ} (h : n = m) {ι : X → Z} {κ : Y → Z} {p : Fin n → X} {q : Fin m → Y}
    (hpq : ∀ k, ι (p k) = κ (q (Fin.cast h k))) (hι : Topology.IsEmbedding ι)
    (hκ : Topology.IsEmbedding κ) {a : Fin n → Circle → X} {b : Fin m → Circle → Y}
    (hda : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hdb : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hea : ∀ i, Topology.IsEmbedding (a i)) (heb : ∀ i, Topology.IsEmbedding (b i))
    (hset : κ '' Manifold3.circleSet b = ι '' Manifold3.circleSet a) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ k, q k ∈ range (b (σ k))) :
    SymmetricProductSpace.mk p ∈ HeegaardFloer.torus (range ∘ a) := by
  choose f hf using exists_range_eq_of_circleSet_eq (a' := fun i => κ ∘ b i)
    (a := fun i => ι ∘ a i) (fun i => hι.comp (hea i)) (fun i => hκ.comp (heb i))
    (pairwise_disjoint_comp hι.injective hda) (pairwise_disjoint_comp hκ.injective hdb)
    (by simpa only [Manifold3.circleSet_comp] using hset)
  have hfinj : Injective f := fun i j e => by
    by_contra hne
    exact disjoint_left.1 (pairwise_disjoint_comp hκ.injective hdb hne) (mem_range_self 1)
      ((hf j).symm.subset (e ▸ (hf i).subset (mem_range_self 1)))
  set g : Fin n → Fin n := fun k => f (σ (Fin.cast h k))
  have hg : Bijective g := Finite.injective_iff_bijective.1
    (hfinj.comp (σ.injective.comp (Fin.cast_injective _)))
  refine ⟨p ∘ (Equiv.ofBijective g hg).symm, fun i => ?_,
    (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨Equiv.ofBijective g hg,
      funext fun k => (congrArg p ((Equiv.ofBijective g hg).symm_apply_apply k)).symm⟩⟩
  set k := (Equiv.ofBijective g hg).symm i with hk
  have hgk : g k = i := (Equiv.ofBijective g hg).apply_symm_apply i
  obtain ⟨t, ht⟩ := (hf _).subset (by
    rw [range_comp]
    exact mem_image_of_mem κ (hσ (Fin.cast h k)) :
      κ (q (Fin.cast h k)) ∈ range (κ ∘ b (σ (Fin.cast h k))))
  refine ⟨t, hι.injective ?_⟩
  show ι (a i t) = ι (p k)
  rw [← hgk]
  exact ht.trans (hpq k).symm

end SmallIsotopy

open SmallIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The moved upper circles of a diagram on the surface of `D` cross the lower circles of `D`. -/
theorem crosses_of_moved {L : Set D.Surface}
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) {E : BalancedDiagram γ}
    (hr : range E.inclusion = range D.inclusion)
    (hl : E.inclusion '' Manifold3.circleSet E.lower = D.inclusion '' Manifold3.circleSet D.lower)
    (hu : E.inclusion '' Manifold3.circleSet E.upper =
      D.inclusion '' (Φ.map 1 '' Manifold3.circleSet D.upper)) :
    HeegaardFloer.CurveFamily.Crosses D.lower (fun j => Φ.map 1 ∘ D.upper j) := by
  have := D.t2Space_surface
  have := D.secondCountableTopology_surface
  have := E.t2Space_surface
  have := E.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : LocallyCompactSpace E.Surface := ChartedSpace.locallyCompactSpace ℂ E.Surface
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_range_eq E.contMDiff D.contMDiff
    E.isEmbedding D.isEmbedding E.injective_mfderiv D.injective_mfderiv hr
  set b := fun j => Φ.map 1 ∘ D.upper j
  have hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j) := fun j =>
    (D.upper_isSmoothEmbedding j).diffeomorph_comp (Φ.map 1)
  have hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)) := fun i j hij => by
    show Disjoint (range (Φ.map 1 ∘ D.upper i)) (range (Φ.map 1 ∘ D.upper j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective (Φ.map 1).injective (D.upper_pairwise_disjoint hij)
  have himage : ∀ (c : Fin E.size → Circle → E.Surface) (A : Set D.Surface),
      E.inclusion '' Manifold3.circleSet c = D.inclusion '' A →
      Manifold3.circleSet (fun i => e ∘ c i) = A := fun c A h => by
    refine D.isEmbedding.injective.image_injective (Eq.trans ?_ h)
    simp only [Manifold3.circleSet, image_iUnion, range_comp, image_image, he]
  have hEl := fun i => (E.lower_isSmoothEmbedding i).diffeomorph_comp e
  have hEu := fun i => (E.upper_isSmoothEmbedding i).diffeomorph_comp e
  have hcr := FloerAnalysis.MOV.crosses_comp e (fun i => (E.lower_isSmoothEmbedding i).contMDiff)
    (fun i => (E.upper_isSmoothEmbedding i).contMDiff) E.transverse
  intro i j s t hst
  obtain ⟨i', hi'⟩ := exists_range_eq_of_circleSet_eq (a' := D.lower) (a := fun k => e ∘ E.lower k)
    (fun k => (hEl k).isEmbedding) (fun k => (D.lower_isSmoothEmbedding k).isEmbedding)
    (pairwise_disjoint_comp e.injective E.lower_pairwise_disjoint) D.lower_pairwise_disjoint
    (himage _ _ hl).symm i
  obtain ⟨j', hj'⟩ := exists_range_eq_of_circleSet_eq (a' := b) (a := fun k => e ∘ E.upper k)
    (fun k => (hEu k).isEmbedding) (fun k => (hb k).isEmbedding)
    (pairwise_disjoint_comp e.injective E.upper_pairwise_disjoint) hbd
    ((himage E.upper _ hu).trans (Manifold3.circleSet_comp _ _).symm).symm j
  have hswap : ∀ x y : ℂ, ((starRingEnd ℂ) x * y).im = -((starRingEnd ℂ) y * x).im := fun x y => by
    simp [Complex.mul_im]
    ring
  refine FloerAnalysis.HS.transverse_of_range_eq (D.lower_isSmoothEmbedding i) (hEu j') (hb j) hj'
    (fun s t hst' => ?_) hst
  rw [hswap, neg_ne_zero]
  refine FloerAnalysis.HS.transverse_of_range_eq (hEu j') (hEl i') (D.lower_isSmoothEmbedding i) hi'
    (fun s t hst'' => ?_) hst'.symm
  rw [hswap, neg_ne_zero]
  exact hcr _ _ _ _ hst''.symm

/-- **Small isotopies of the upper circles.**  The crossings `p` have neighbourhoods `W` so that
for every diagram `E` with the surface and lower circles of `D` and the upper circles moved by an
isotopy of compact support, a generator of `E` made of moved points whose tracks stay in `W` has
the structure of `p`, provided classes of crossings depend on surface and circles alone. -/
theorem exists_nhds_isGeneratorSpinc_upper
    (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
      A.HasClassAt P s → B.HasClassAt P s)
    (p : Fin D.size → D.Surface) :
    ∃ W : Fin D.size → Set D.Surface, (∀ k, W k ∈ 𝓝 (p k)) ∧
      ∀ (x : D.Generator), SymmetricProductSpace.mk p = (x : D.SymProduct) →
      ∀ ⦃L : Set D.Surface⦄, IsCompact L →
      ∀ (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) (E : BalancedDiagram γ),
        range E.inclusion = range D.inclusion →
        E.inclusion '' Manifold3.circleSet E.lower =
          D.inclusion '' Manifold3.circleSet D.lower →
        E.inclusion '' Manifold3.circleSet E.upper =
          D.inclusion '' (Φ.map 1 '' Manifold3.circleSet D.upper) →
      ∀ (h : E.size = D.size) (x' : E.Generator) (p' : Fin E.size → E.Surface),
        SymmetricProductSpace.mk p' = (x' : E.SymProduct) →
        (∀ k, ∃ z, E.inclusion (p' k) = D.inclusion (Φ.map 1 z) ∧
          ∀ σ ∈ Icc (0 : ℝ) 1, Φ.map σ z ∈ W (Fin.cast h k)) →
        ∀ s, D.IsGeneratorSpinc x s → E.IsGeneratorSpinc x' s := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨F⟩ := D.nonempty_slabFlow
  obtain ⟨W, hW, hkey⟩ := F.exists_nhds_isGeneratorSpinc D p
  refine ⟨W, hW, fun x hx L hL Φ E hr hl hu h x' p' hp' hnear s hs => ?_⟩
  choose z hz hzW using hnear
  obtain ⟨w', hgl, hlow, hA, hB, hpush⟩ :=
    F.exists_isPushed_pushedDiagram hL Φ (crosses_of_moved D Φ hr hl hu)
  set E₀ := D.pushedDiagram hL Φ (crosses_of_moved D Φ hr hl hu) hgl hlow hA hB
  -- the same points as a tuple of the pushed diagram
  let p₀ : Fin E₀.size → E₀.Surface := fun k => Φ.map 1 (z (Fin.cast h.symm k))
  have hpts : ∀ k, E₀.inclusion (p₀ k) = E.inclusion (p' (Fin.cast h.symm k)) := fun k =>
    (hz _).symm
  have hsame : E₀.SameCurves E := ⟨hr, hl, by
    rw [hu]
    exact congrArg (D.inclusion '' ·) (Manifold3.circleSet_comp _ _).symm⟩
  obtain ⟨σ, τ, hσ, hτ, hinj⟩ := E.exists_perm_mem_circles hp'
  have hinj₀ : Injective p₀ := fun k l e => Fin.cast_injective _
    (hinj (E.isEmbedding.injective
      ((hpts k).symm.trans ((congrArg E₀.inclusion e).trans (hpts l)))))
  have hl₀ : SymmetricProductSpace.mk p₀ ∈ HeegaardFloer.torus (range ∘ E₀.lower) :=
    mk_mem_torus h.symm hpts E₀.isEmbedding E.isEmbedding E₀.lower_pairwise_disjoint
      E.lower_pairwise_disjoint (fun i => (E₀.lower_isSmoothEmbedding i).isEmbedding)
      (fun i => (E.lower_isSmoothEmbedding i).isEmbedding) hsame.lower σ hσ
  have hu₀ : SymmetricProductSpace.mk p₀ ∈ HeegaardFloer.torus (range ∘ E₀.upper) :=
    mk_mem_torus h.symm hpts E₀.isEmbedding E.isEmbedding E₀.upper_pairwise_disjoint
      E.upper_pairwise_disjoint (fun i => (E₀.upper_isSmoothEmbedding i).isEmbedding)
      (fun i => (E.upper_isSmoothEmbedding i).isEmbedding) hsame.upper τ hτ
  have hrange : range (E₀.inclusion ∘ p₀) = range (E.inclusion ∘ p') := by
    rw [show E₀.inclusion ∘ p₀ = (E.inclusion ∘ p') ∘ Fin.cast h.symm from funext hpts]
    exact (finCongr h.symm).surjective.range_comp _
  have hs₀ : E₀.IsGeneratorSpinc ⟨_, hl₀, hu₀⟩ s := by
    refine hkey x hx hpush (Φ.map 1).injective Φ.map_zero _ p₀ rfl (fun k => ?_) s hs
    exact ⟨z (Fin.cast h.symm k), rfl, fun t ht => hzW (Fin.cast h.symm k) t ht⟩
  obtain ⟨y, q, hq, hqr, hys⟩ := hfield hsame (⟨_, p₀, rfl, hrange, hs₀⟩ :
    E₀.HasClassAt (range (E.inclusion ∘ p')) s)
  obtain ⟨-, -, -, -, hqinj⟩ := E.exists_perm_mem_circles hq
  rw [range_comp, range_comp] at hqr
  have hqp : SymmetricProductSpace.mk q = (x' : E.SymProduct) :=
    (mk_eq_mk_of_range_eq hqinj hinj (E.isEmbedding.injective.image_injective hqr)).trans hp'
  obtain rfl : y = x' := Subtype.ext (hq.symm.trans hqp)
  exact hys

end FarFloer.Sutured

end
