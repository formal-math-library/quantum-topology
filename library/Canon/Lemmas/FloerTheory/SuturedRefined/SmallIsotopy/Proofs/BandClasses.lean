/-
Lemmas only: realisations and classes across small waves in bands of a capped surface.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.BirthAngles
import Canon.Lemmas.FloerApplications.Signs.Finger.Slices
import Canon.Lemmas.FloerTheory.SuturedRefined.Finger.Proofs.Classes
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.BandPullback
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.RealisedPairs
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.Translate
import Canon.Lemmas.FloerAnalysis.ISO.CornerBands
import Canon.Lemmas.Sutured.GeneratorSpinc.PushedTrack

/-!
# Small waves in bands of a capped surface

Bands inside a capping are read on the surfaces of the diagrams that realise pairs.  So pairs
whose second families are small waves in one set of bands are realised together, and the classes
of nearby crossings agree: across a translate of the cores, and across a finger at a tangency.

## Main results

* `FarFloer.Sutured.Nodes.exists_isRealisedBy_bandCurve`: realisations of small waves.
* `FarFloer.Sutured.Nodes.exists_nhds_classes_translate`: classes across a translate.
* `FarFloer.Sutured.Nodes.exists_delta_classes_finger`: classes across a finger.
-/

noncomputable section

open Set Filter Function HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily IsTransverse bandCurve wave isCircleSystem_comp_exp
  isTransverse_comp_exp)
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram)
open scoped Manifold ContDiff Topology

namespace FarFloer.Sutured.Nodes

/-- Small waves are small families. -/
theorem isSmallFamily_wave {n : ℕ} {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) :
    IsSmallFamily fun (_ : Fin n) => wave v := fun _ => by
  refine ⟨Isotopy.contDiff_wave v, Isotopy.periodic_wave v,
    fun t => (Isotopy.abs_wave_le v t).trans_lt hv, fun t => ?_⟩
  have hd : HasDerivAt (wave v) (wave (-v.2, v.1) t) t := by
    refine (((Real.hasDerivAt_sin t).const_mul v.1).fun_add
      ((Real.hasDerivAt_cos t).const_mul v.2)).congr_deriv ?_
    simp [wave]
    ring
  rw [hd.deriv]
  exact (Isotopy.abs_wave_le _ t).trans_lt (by simpa [add_comm] using hv)

/-- A tuple with the range of one without repetition, as long, has no repetition. -/
theorem injective_of_range_eq {X : Type*} {n m : ℕ} {f : Fin n → X} {g : Fin m → X} (h : m = n)
    (hg : Injective g) (hr : range f = range g) : Injective f := by
  choose σ hσ using fun i => hr.symm.subset (mem_range_self i)
  have hσi : Injective σ := fun i j hij => hg ((hσ i).symm.trans ((congrArg f hij).trans (hσ j)))
  have hσs : Surjective σ :=
    ((Finite.injective_iff_surjective_of_equiv (finCongr h)).1 hσi)
  intro k l hkl
  obtain ⟨i, rfl⟩ := hσs k
  obtain ⟨j, rfl⟩ := hσs l
  exact congrArg σ (hg ((hσ i).symm.trans (hkl.trans (hσ j))))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D E : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size} {K' : Set C.Closed} {a : Fin D.size → Circle → C.Closed}

/-- A wave on the surface of a diagram is the preimage of half of it. -/
theorem circleSet_bandCurve_readMap {n : ℕ} {G : Fin n → ℝ × ℝ → C.Closed}
    {e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} {G' : Fin n → ℝ × ℝ → E.Surface}
    (hG : IsBandFamily K' G) (hG' : IsBandLift (readMap C e) G G') {v : ℝ × ℝ}
    (hv : |v.1| + |v.2| ≤ 1 / 2) :
    circleSet (bandCurve G' ((2 : ℝ) • v)) = (readMap C e).symm '' circleSet (bandCurve G v) := by
  obtain ⟨hsub, himg⟩ := circleSet_bandCurve_lift hG hG' hv
  rw [← himg]
  exact ((readMap C e).toPartialEquiv.symm_image_image_of_subset_source hsub).symm

/-- The crossings of two generators with points indexed by one set, numbered alike. -/
theorem exists_matched_tuple {A B : BalancedDiagram γ} {n : ℕ} {f g : Fin n → M}
    (hn : B.size = n) (hBA : B.size = A.size) {x : A.Generator} {p : Fin A.size → A.Surface}
    (hp : SymmetricProductSpace.mk p = (x : A.SymProduct))
    (hpf : range (A.inclusion ∘ p) = range f) {x' : B.Generator} {q : Fin B.size → B.Surface}
    (hq : SymmetricProductSpace.mk q = (x' : B.SymProduct))
    (hqg : range (B.inclusion ∘ q) = range g) :
    ∃ q' : Fin B.size → B.Surface, SymmetricProductSpace.mk q' = (x' : B.SymProduct) ∧
      ∀ k, ∃ j, A.inclusion (p (Fin.cast hBA k)) = f j ∧ B.inclusion (q' k) = g j := by
  obtain ⟨-, -, -, -, hpinj⟩ := A.exists_perm_mem_circles hp
  obtain ⟨-, -, -, -, hqinj⟩ := B.exists_perm_mem_circles hq
  choose j hj using fun k => hpf.subset (mem_range_self k)
  have hjinj : Injective j := fun k l hkl =>
    hpinj (A.isEmbedding.injective ((hj k).symm.trans ((congrArg f hkl).trans (hj l))))
  have hginj : Injective g :=
    injective_of_range_eq hn (B.isEmbedding.injective.comp hqinj) hqg.symm
  choose l hl using fun k : Fin B.size => hqg.symm.subset (mem_range_self (j (Fin.cast hBA k)))
  have hlinj : Injective l := fun k k' h => Fin.cast_injective hBA (hjinj (hginj
    ((hl k).symm.trans ((congrArg (B.inclusion ∘ q) h).trans (hl k')))))
  exact ⟨q ∘ l, (SmallIsotopy.mk_eq_mk_of_range_eq (hqinj.comp hlinj) hqinj
    ((Finite.injective_iff_surjective.1 hlinj).range_comp q)).trans hq,
    fun k => ⟨j (Fin.cast hBA k), (hj _).symm, hl k⟩⟩

variable {G : Fin D.size → ℝ × ℝ → C.Closed}

/-- **Small waves are realised together.** -/
theorem exists_isRealisedBy_bandCurve (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K')
    {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1 / 2) (hv' : |v'.1| + |v'.2| < 1 / 2)
    (hp' : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G v'))
    (hE : IsRealisedBy (C := C) (hs := hs) (a, bandCurve G v) E) :
    ∃ E', IsRealisedBy (C := C) (hs := hs) (a, bandCurve G v') E' := by
  have := E.t2Space_surface
  have := E.secondCountableTopology_surface
  have : LocallyCompactSpace E.Surface := ChartedSpace.locallyCompactSpace ℂ E.Surface
  have : SigmaCompactSpace E.Surface := inferInstance
  obtain ⟨e, -, he⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E D hE.range_inclusion.symm
  set ι := readMap C e
  obtain ⟨G', hG'⟩ := exists_bandLift ι contMDiffOn_readMap.1 contMDiffOn_readMap.2 hG
    (by rw [readMap_target]; exact hK)
  have h2 : ∀ w : ℝ × ℝ, |w.1| + |w.2| < 1 / 2 → |((2 : ℝ) • w).1| + |((2 : ℝ) • w).2| < 1 :=
    fun w hw => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_two]; linarith
  obtain ⟨L, hL, Φ, hΦ, -⟩ :=
    exists_graphPush hG'.1 (isSmallFamily_wave (h2 v hv)) (isSmallFamily_wave (h2 v' hv'))
  have hmoved : Φ.map 1 '' circleSet E.upper = ι.symm '' circleSet (bandCurve G v') := by
    rw [eq_readMap_symm he hE.upper, ← circleSet_bandCurve_readMap hG hG' hv.le,
      ← circleSet_bandCurve_readMap hG hG' hv'.le]
    simp only [circleSet, image_iUnion, hG'.1.range_bandCurve, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext fun t => hΦ i t)
  have hu : circleSet (fun j => Φ.map 1 ∘ E.upper j) = ι.symm '' circleSet (bandCurve G v') :=
    (Manifold3.circleSet_comp _ _).trans hmoved
  obtain ⟨hat, hbt⟩ := hp'.subset_target
  have hcr : CurveFamily.Crosses E.lower fun j => Φ.map 1 ∘ E.upper j :=
    crosses_readMap hp'.lower.isSmoothEmbedding hp'.lower.disjoint hp'.upper.isSmoothEmbedding
      hp'.upper.disjoint hp'.crosses hat hbt E.lower_isSmoothEmbedding E.lower_pairwise_disjoint
      (fun j => (E.upper_isSmoothEmbedding j).diffeomorph_comp (Φ.map 1))
      (SmallIsotopy.pairwise_disjoint_comp (Φ.map 1).injective E.upper_pairwise_disjoint)
      (eq_readMap_symm he hE.lower) hu
  obtain ⟨F⟩ := E.nonempty_slabFlow
  obtain ⟨w', hgl, hlow, hA, hB, -⟩ := F.exists_isPushed_pushedDiagram hL Φ hcr
  refine ⟨E.pushedDiagram hL Φ hcr hgl hlow hA hB, hE.range_inclusion, hE.lower, ?_⟩
  show E.inclusion '' circleSet (fun j => Φ.map 1 ∘ E.upper j) = _
  rw [hu, image_readMap_symm he]

variable (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
  A.HasClassAt P s → B.HasClassAt P s)

include hfield in
/-- **Classes across a small translate of the cores.** -/
theorem exists_nhds_classes_translate (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K')
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G 0)) :
    ∃ U : C.Closed → Set C.Closed,
      (∀ z ∈ circleSet a ∩ circleSet (bandCurve G 0), U z ∈ 𝓝 z) ∧
      ∀ᶠ c in 𝓝 (0 : ℝ),
        IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (c, 0)) →
        ∀ E E', IsRealisedBy (C := C) (hs := hs) (a, bandCurve G 0) E →
        IsRealisedBy (C := C) (hs := hs) (a, bandCurve G (c, 0)) E' →
        ∀ (r : Fin D.size → C.Closed) (T : C.Closed → C.Closed),
        range r ⊆ circleSet a ∩ circleSet (bandCurve G 0) → (∀ k, T (r k) ∈ U (r k)) →
        ∀ s s', E.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ r)) s →
          E'.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ T ∘ r)) s' → s = s' := by
  classical
  by_cases hex : ∃ E, IsRealisedBy (C := C) (hs := hs) (a, bandCurve G 0) E
  swap
  · exact ⟨fun _ => univ, fun z _ => univ_mem,
      Eventually.of_forall fun c _ E _ hE => absurd ⟨E, hE⟩ hex⟩
  obtain ⟨E₀, hE₀⟩ := hex
  have hn₀ := hE₀.size_eq hp
  have := E₀.t2Space_surface
  obtain ⟨e, -, he⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E₀ D hE₀.range_inclusion.symm
  set ι := readMap C e
  obtain ⟨G', hG'⟩ := exists_bandLift ι contMDiffOn_readMap.1 contMDiffOn_readMap.2 hG
    (by rw [readMap_target]; exact hK)
  have hcore : circleSet (bandCurve G' 0) = circleSet E₀.upper := by
    rw [← smul_zero (2 : ℝ), circleSet_bandCurve_readMap hG hG' (by simp)]
    exact (eq_readMap_symm he hE₀.upper).symm
  have : Nonempty E₀.Surface := ⟨E₀.lower ⟨0, hn₀ ▸ hs⟩ 1⟩
  have : Finite E₀.Generator :=
    (FloerAnalysis.finite_generators E₀.isCurveFamily_lower E₀.isCurveFamily_upper
      E₀.transverse).to_subtype
  choose P hP using fun y : E₀.Generator =>
    SymmetricProductSpace.mk_surjective (y : E₀.SymProduct)
  choose W hW hev using fun y : E₀.Generator =>
    exists_nhds_isGeneratorSpinc_upperWave E₀ hfield hG'.1 hcore (P y)
  refine ⟨fun z => {w | ∀ y k, P y k = ι.symm z → ι.symm w ∈ W y k}, fun z hz => ?_, ?_⟩
  · have hzt : z ∈ ι.target := readMap_target (e := e) ▸ hp.subset_target.1 hz.1
    show ∀ᶠ w in 𝓝 z, ∀ y k, P y k = ι.symm z → ι.symm w ∈ W y k
    refine eventually_all.2 fun y => eventually_all.2 fun k => ?_
    by_cases hk : P y k = ι.symm z
    · filter_upwards [(ι.continuousAt_symm hzt).eventually_mem (hk ▸ hW y k)] with w hw using
        fun _ => hw
    · exact Eventually.of_forall fun w h => absurd h hk
  have htwo : Tendsto (fun c : ℝ => 2 * c) (𝓝 0) (𝓝 0) := by
    simpa [Pi.mul_def] using ((continuous_const (y := (2 : ℝ))).mul continuous_id).tendsto (0 : ℝ)
  have hhalf : ∀ᶠ c in 𝓝 (0 : ℝ), |c| < 1 / 2 :=
    (continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simp)
  filter_upwards [htwo.eventually (eventually_all.2 hev), hhalf] with c hc hcs hq E E' hE hE' r T
    hrA hT s s' hs' hs''
  obtain ⟨x, p₀, hp₀, hP₀, hsx⟩ := hfield (hE.sameCurves hE₀) hs'
  have hPx : range (E₀.inclusion ∘ P x) = range (D.inclusion ∘ C.map.symm ∘ r) := by
    rw [← hP₀, range_comp, range_comp, range_eq_of_mk_eq ((hP x).trans hp₀.symm)]
  obtain ⟨x', q', hq', hQ', hsx'⟩ := hs''
  have hn' : E'.size = E₀.size := (hE'.size_eq hq).trans hn₀.symm
  obtain ⟨p', hp', hjp⟩ := exists_matched_tuple (hE'.size_eq hq) hn' (hP x) hPx hq' hQ'
  refine (E'.existsUnique_isGeneratorSpinc x').unique ?_ hsx'
  refine hc x x (hP x) E' (hE'.range_inclusion.trans hE₀.range_inclusion.symm)
    (hE'.lower.trans hE₀.lower.symm) ?_ hn' x' p' hp' (fun k => ?_) s hsx
  · rw [show ((2 * c, (0 : ℝ)) : ℝ × ℝ) = (2 : ℝ) • (c, (0 : ℝ)) by simp,
      circleSet_bandCurve_readMap hG hG' (by simpa using hcs.le), image_readMap_symm he]
    exact hE'.upper
  · obtain ⟨j, hj, hj'⟩ := hjp k
    exact ⟨ι.symm (T (r j)),
      hT j x _ (E₀.isEmbedding.injective (hj.trans (inclusion_readMap_symm he _).symm)),
      hj'.trans (inclusion_readMap_symm he _).symm⟩

include hfield in
/-- **Classes across a small finger.** -/
theorem exists_delta_classes_finger (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K')
    {s : ℝ} {i₀ : Fin D.size} {u₀ ρ : ℝ} {q : ℝ → ℝ}
    (W : Signs.IsTangencyAt G (fun _ u => s * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ)
    {t : ℝ} (ht : |t| < 1 / 4)
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (t, 0)))
    {E₀ : BalancedDiagram γ} (hE₀ : IsRealisedBy (C := C) (hs := hs) (a, bandCurve G (t, 0)) E₀) :
    ∃ δ > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (-(c * s), 0)) →
      IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (c * s, 0)) →
      ∀ E E', IsRealisedBy (C := C) (hs := hs) (a, bandCurve G (-(c * s), 0)) E →
      IsRealisedBy (C := C) (hs := hs) (a, bandCurve G (c * s, 0)) E' →
      ∀ T, Signs.IsBandShift G δ a (bandCurve G (-(c * s), 0)) (bandCurve G (c * s, 0)) T →
      ∀ r : Fin D.size → C.Closed, (∀ k, r k ∈ range (a k)) →
        range r ⊆ circleSet (bandCurve G (-(c * s), 0)) →
      ∀ sp sp', E.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ r)) sp →
        E'.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ T ∘ r)) sp' → sp = sp' := by
  classical
  have := E₀.t2Space_surface
  have hn := hE₀.size_eq hp
  obtain ⟨e, -, he⟩ := BalancedDiagram.exists_diffeomorph_of_range_eq E₀ D hE₀.range_inclusion.symm
  set ι := readMap C e
  have hιd : ∀ {x}, x ∈ ι.source → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι x := fun {x} hx =>
    (contMDiffOn_readMap.1.contMDiffAt (ι.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  -- the bands numbered as the circles of the diagram
  set Gc : Fin E₀.size → ℝ × ℝ → C.Closed := fun i => G (Fin.cast hn i)
  have hGc : IsBandFamily K' Gc := ⟨fun i => hG.isBand _,
    fun i j p p' hp hp' h => Fin.cast_injective hn (hG.eq_of_apply_eq _ _ p p' hp hp' h),
    fun i => hG.notMem _⟩
  have hGcset : ∀ v, circleSet (bandCurve Gc v) = circleSet (bandCurve G v) := fun v =>
    (finCongr hn).surjective.iUnion_comp fun i => range (bandCurve G v i)
  obtain ⟨G', hG'⟩ := exists_bandLift ι contMDiffOn_readMap.1 contMDiffOn_readMap.2 hGc
    (by rw [readMap_target]; exact hK)
  have hlift : ∀ v : ℝ × ℝ, |v.1| + |v.2| ≤ 1 / 2 →
      E₀.inclusion '' circleSet (bandCurve G' ((2 : ℝ) • v)) =
        D.inclusion '' (C.map.symm '' circleSet (bandCurve G v)) := fun v hv => by
    rw [circleSet_bandCurve_readMap hGc hG' hv, image_readMap_symm he, hGcset]
  obtain ⟨hat, -⟩ := hp.subset_target
  have hlow := eq_readMap_symm he hE₀.lower
  obtain ⟨hlsrc, idx, hidx⟩ := exists_index_readMap hat hp.lower.isSmoothEmbedding hp.lower.disjoint
    E₀.lower_isSmoothEmbedding E₀.lower_pairwise_disjoint hlow
  -- the circles read on the capped surface
  have hexp : ∀ {X : Type} {n : ℕ} (f : Fin n → Circle → X) (z : X),
      (∃ j σ, (f j ∘ Circle.exp) σ = z) ↔ z ∈ circleSet f := fun f z => by
    simp only [circleSet, mem_iUnion, ← Circle.exp_surjective.range_comp, mem_range]
  have hmem : ∀ i θ y, |y| ≤ 1 →
      (G' i (θ, y) ∈ circleSet E₀.lower ↔ Gc i (θ, y / 2) ∈ circleSet a) := by
    intro i θ y hy
    obtain ⟨hsrc, hG'y⟩ := hG'.2 i θ y hy
    rw [hlow, ← hG'y]
    exact ⟨fun ⟨z, hz, hze⟩ => by rwa [← hze, ι.right_inv (readMap_target (e := e) ▸ hat hz)],
      fun h => ⟨_, h, ι.left_inv hsrc⟩⟩
  have hcore : ∀ i, (ι ∘ fun v => G' i (v, 0)) = fun v => Gc i (v, 0) := fun i => funext fun v => by
    rw [comp_apply, (hG'.2 i v 0 (by simp)).2, zero_div]
  -- the tangency on the surface of the diagram
  have W' : Signs.IsTangencyAt G' (fun _ u => 2 * s * Real.sin u)
      (fun j => E₀.lower j ∘ Circle.exp) (Fin.cast hn.symm i₀) u₀ (fun u => 2 * q u) ρ := by
    refine ⟨fun i => ?_, fun i j σ u hu hju => ?_, fun i j σ u hju hne => ?_, W.radius_pos,
      W.radius_lt, contDiffOn_const.mul W.contDiffOn, by simp [W.apply_eq_zero],
      by rw [deriv_const_mul_field, W.deriv_eq_zero, mul_zero], ?_, fun u y hu hy => ?_⟩
    · obtain ⟨x₁, x₂, hx⟩ := W.twoCrossing (Fin.cast hn i)
      exact ⟨x₁, x₂, by simpa only [mul_assoc] using hx.const_mul two_pos⟩
    · have hu' : s * Real.sin u = 0 := by simpa [mul_assoc] using hu
      obtain ⟨j', σ', h'⟩ := (hexp a _).2
        ((hmem i u 0 (by simp)).1 ((hexp E₀.lower _).1 ⟨j, σ, hju⟩))
      exact W.ne_of_eq_zero (Fin.cast hn i) j' σ' u hu' (by simpa [Gc] using h')
    · set pt := G i₀ (u₀, 0) with hpt
      set i' := Fin.cast hn i
      have hsrc := (hG'.2 i u 0 (by simp)).1
      have hιu : ι (G' i (u, 0)) = G i' (u, 0) := congrFun (hcore i) u
      have hne' : G i' (u, 0) ≠ pt := fun h => by
        obtain ⟨hsrc₀, hι₀⟩ := hG'.2 (Fin.cast hn.symm i₀) u₀ 0 (by simp)
        exact hne (ι.injOn hsrc hsrc₀ (hιu.trans (h.trans (by simp [hι₀, Gc, hpt]))))
      -- the core away from the tangency
      set α : Fin 1 → ℝ → C.Closed := fun _ v => if G i' (v, 0) = pt then C.base else G i' (v, 0)
      have hαe : ∀ v, G i' (v, 0) ≠ pt → α 0 =ᶠ[𝓝 v] fun v => G i' (v, 0) := fun v hv => by
        filter_upwards [((hG.isBand i').contMDiff.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousAt.eventually_ne hv] with w hw
        exact if_neg hw
      have hv : ∀ v, G i' (v, 0) ≠ pt →
          curveVelocity (α 0) v = curveVelocity (fun v => G i' (v, 0)) v := fun v hv =>
        congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) (hαe v hv).mfderiv_eq
      have hswap : ∀ x y : ℂ, signedArea x y = -signedArea y x := fun x y => by
        simp [signedArea]
        ring
      have hsys : ∀ {c : Circle → C.Closed}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
          Isotopy.IsCircleSystem (∅ : Set C.Closed) fun _ : Fin 1 => c ∘ Circle.exp := fun hc =>
        isCircleSystem_comp_exp (fun _ => hc) (fun k l hkl => absurd (Subsingleton.elim k l) hkl)
          fun _ => disjoint_empty _
      have htr : IsTransverse α fun _ : Fin 1 => a (idx j) ∘ Circle.exp := by
        intro k l v θ hvθ
        obtain rfl : k = 0 := Subsingleton.elim _ _
        by_cases hb : G i' (v, 0) = pt
        · simp only [α, hb, if_true, comp_apply] at hvθ
          exact absurd (hvθ ▸ hat (mem_iUnion.2 ⟨idx j, Circle.exp θ, rfl⟩)) C.base_notMem
        · simp only [α, if_neg hb] at hvθ
          rw [hv v hb, hswap, neg_ne_zero]
          exact W.transverse i' (idx j) θ v hvθ.symm hb
      have key := htr.of_range_eq (hsys (hp.lower.isSmoothEmbedding (idx j))) (hsys (hlsrc j).2)
        (fun _ => ⟨0, by
          rw [Circle.exp_surjective.range_comp, Circle.exp_surjective.range_comp, hidx]⟩) 0 0 u σ
        (by simp only [α, if_neg hne', comp_apply]; exact hιu.symm.trans (congrArg ι hju.symm))
      rw [hv u hne', hswap, neg_ne_zero] at key
      set c₁ : ℝ → E₀.Surface := E₀.lower j ∘ Circle.exp
      set c₂ : ℝ → E₀.Surface := fun v => G' i (v, 0)
      have hc₁ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c₁ σ :=
        ((E₀.lower_isSmoothEmbedding j).contMDiff.comp contMDiff_circleExp).mdifferentiable
          (by simp) σ
      have hc₂ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c₂ u :=
        ((hG'.1.isBand i).contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff
          ).mdifferentiable (by simp) u
      set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ι (c₂ u)
      have hd₁ : curveVelocity (ι ∘ c₁) σ = L (curveVelocity c₁ σ) := by
        have h := mfderiv_comp_apply σ (hιd (show c₁ σ ∈ ι.source from hju ▸ hsrc)) hc₁ (1 : ℝ)
        rw [show c₁ σ = c₂ u from hju] at h
        exact h
      have hd₂ : curveVelocity (ι ∘ c₂) u = L (curveVelocity c₂ u) :=
        mfderiv_comp_apply u (hιd hsrc) hc₂ (1 : ℝ)
      change signedArea (curveVelocity (ι ∘ c₁) σ) (curveVelocity (fun v => Gc i (v, 0)) u) ≠ 0
        at key
      rw [← hcore i, hd₁, hd₂] at key
      intro h0
      have harea : ∀ x y : ℂ, signedArea x y = ((starRingEnd ℂ) x * y).im := fun x y => by
        simp [signedArea]
        ring
      rw [harea, MOV.im_conj_mul_apply, ← harea, h0, mul_zero] at key
      exact key rfl
    · have hd : deriv (fun u => 2 * q u) = fun u => 2 * deriv q u :=
        funext fun u => deriv_const_mul_field _
      rw [hd, deriv_const_mul_field]
      nlinarith [W.birth]
    · rw [hexp, hmem _ u y (hy.trans W.radius_lt.le), ← hexp a,
        show Gc (Fin.cast hn.symm i₀) = G i₀ from rfl, W.square u (y / 2) hu
          (by rw [abs_div, abs_two]; linarith [abs_nonneg y])]
      constructor <;> intro h <;> linarith
  have ht2 : |((2 : ℝ) • (t, (0 : ℝ))).1| + |((2 : ℝ) • (t, (0 : ℝ))).2| < 1 := by
    simp [abs_mul]
    linarith
  have hupper : circleSet E₀.upper =
      ⋃ i, range fun v => G' i (v, wave ((2 : ℝ) • (t, (0 : ℝ))) v) := by
    rw [E₀.isEmbedding.injective.image_injective (hE₀.upper.trans
      (hlift (t, 0) (by rw [abs_zero, add_zero]; linarith)).symm)]
    exact iUnion_congr fun i => hG'.1.range_bandCurve _ i
  obtain ⟨δ, hδ, hev⟩ :=
    exists_classes_finger E₀ hfield hG'.1 (isSmallFamily_wave ht2) hupper W'
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * s| < 1 / 4 := by
    have h : Tendsto (fun c : ℝ => |c * s|) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.mul continuous_const).abs).tendsto (0 : ℝ)
    exact nhdsWithin_le_nhds (h.eventually_lt_const (by norm_num))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev, hsmall] with c hc hcs hm hq E E' hE hE' T hT r hra hrm sp sp' hsp hsp'
  have him : ∀ f : Fin D.size → C.Closed,
      E₀.inclusion '' range (ι.symm ∘ f ∘ idx) = range (D.inclusion ∘ C.map.symm ∘ f) := fun f => by
    rw [← comp_assoc ι.symm f idx, idx.surjective.range_comp, ← range_comp]
    exact congrArg range (funext fun k => inclusion_readMap_symm he _)
  have hcs2 : |(c * s, (0 : ℝ)).1| + |(c * s, (0 : ℝ)).2| ≤ 1 / 2 := by
    rw [abs_zero, add_zero]
    linarith
  refine hc E E' (hE.range_inclusion.trans hE₀.range_inclusion.symm)
    (hE'.range_inclusion.trans hE₀.range_inclusion.symm) (hE.lower.trans hE₀.lower.symm)
    (hE'.lower.trans hE₀.lower.symm) ?_ ?_ ((hE.size_eq hm).trans hn.symm)
    ((hE'.size_eq hq).trans hn.symm) (ι.symm ∘ r ∘ idx) (ι.symm ∘ (T ∘ r) ∘ idx) (fun k => ?_)
    (fun k => ?_) sp (by rw [him]; exact hsp) sp' (by rw [him]; exact hsp')
  · rw [hE.upper, ← hlift (-(c * s), 0) (by simpa [abs_neg] using hcs2)]
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
    ring_nf
  · rw [hE'.upper, ← hlift (c * s, 0) hcs2]
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
    ring_nf
  · obtain ⟨θ, hθ⟩ := (hidx k).superset (hra (idx k))
    exact ⟨θ, (ι.left_inv ((hlsrc k).1 (mem_range_self θ))).symm.trans (congrArg ι.symm hθ)⟩
  · obtain ⟨hTq, i, p, p', hp1, hp'1, hδp, hGp, hGp'⟩ :=
      hT (r (idx k)) ⟨mem_iUnion.2 ⟨idx k, hra (idx k)⟩, hrm (mem_range_self _)⟩
    have hb : ∀ (z : C.Closed) (w : ℝ) (p : ℝ × ℝ), |w| < 1 / 4 → |p.2| < 1 →
        z ∈ circleSet (bandCurve G (w, 0)) → G i p = z → |2 * p.2| < 1 := by
      intro z w p hw hp hz hGp
      obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      rw [hG.range_bandCurve] at hj
      obtain ⟨θ, hθ⟩ := hj
      have hle : |wave (w, 0) θ| ≤ |w| := by simpa using Isotopy.abs_wave_le (w, 0) θ
      have heq := hGp.trans hθ.symm
      obtain rfl := hG.eq_of_apply_eq i j p (θ, _) hp (hle.trans_lt (by linarith)) heq
      obtain ⟨h2, -⟩ := (hG.isBand i).injective p (θ, _) hp (hle.trans_lt (by linarith)) heq
      replace h2 : p.2 = wave (w, 0) θ := h2
      rw [h2, abs_mul, abs_two]
      linarith
    have hpull : ∀ (z : C.Closed) (p : ℝ × ℝ), |2 * p.2| < 1 → G i p = z →
        G' (Fin.cast hn.symm i) (p.1, 2 * p.2) = ι.symm z := fun z p hp hz => by
      obtain ⟨hsrc, himg⟩ := hG'.2 (Fin.cast hn.symm i) p.1 (2 * p.2) hp.le
      refine (ι.left_inv hsrc).symm.trans (congrArg ι.symm (himg.trans ?_))
      simpa [Gc] using hz
    have h₁ := hb _ _ p (by rwa [abs_neg]) hp1 (hrm (mem_range_self _)) hGp
    have h₂ := hb _ _ p' hcs hp'1 hTq.2 hGp'
    exact ⟨Fin.cast hn.symm i, (p.1, 2 * p.2), (p'.1, 2 * p'.2), h₁, h₂, hδp,
      hpull _ p h₁ hGp, hpull _ p' h₂ hGp'⟩

end FarFloer.Sutured.Nodes

end
