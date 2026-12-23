/-
The first stage of the algorithm for nice diagrams, from a diagram adapted to a surface.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Stage
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.AddedCurves
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.CompletedEdges
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.ConnectedClosure
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.CornerLayout
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.Proofs.Reparametrised
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.StraightEnds
import Canon.Lemmas.FloerTheory.SuturedDecomposition.VelocityDifferential
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.MOV.VelocityComp
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.Lemmas.Sutured.CappedDiagram.Basic

/-!
# The first stage

The edges of a cut are straightened at the ends, completed in the double of the surface, and
joined by short curves over the ends to two families of closed curves in a connected closed
surface.  The surface of the diagram, pushed under the dips, lies in it as an open part, which
gives a stage with the same generators.

## Main results

* `FarFloer.Sutured.exists_firstStage`: the first stage.
-/

noncomputable section

open Set Filter Function Topology Sutured Sutured.Nice
open HeegaardFloer (velocity)
open HeegaardFloer.CurveFamily (IsCurveFamily Crosses)
open scoped Manifold ContDiff ComplexConjugate

namespace FarFloer.Sutured

section Curves

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A curve smooth in the angle is smooth. -/
theorem contMDiff_of_smooth_angle {c : Circle → X}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ)) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c :=
  Manifold.isLocalDiffeomorph_circleExp.contMDiff_of_comp Circle.exp_surjective hc

/-- A function is critical along a curve at a point iff its differential kills the velocity
there. -/
theorem mfderiv_velocity_eq_zero_iff {c : Circle → X} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    {s : Circle} {φ : X → ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (c s)) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (c s) (velocity c s) = 0 ↔
      mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (φ ∘ c) s = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [mfderiv_velocity_eq_comp hc hφ, h]; rfl⟩
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  set q : ℝ → Circle := fun θ => Circle.exp θ₀ * Circle.exp θ
  have hq : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ q 0 := by
    have h1 : q = Circle.exp ∘ fun θ => θ₀ + θ := funext fun θ => (Circle.exp_add θ₀ θ).symm
    let T : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
      { toEquiv := Equiv.addLeft θ₀
        contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
        contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
    rw [h1]
    exact IsLocalDiffeomorphAt.comp (𝓡 1) Circle (T.isLocalDiffeomorph 0)
      (Manifold.isLocalDiffeomorph_circleExp _)
  have hcancel : ∀ (T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) (K : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ),
      Surjective T → K (T 1) = 0 → K = 0 := fun T K hT h1 => ContinuousLinearMap.ext fun v => by
    obtain ⟨r, rfl⟩ := hT v
    rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, h1, smul_zero]
    rfl
  rw [mfderiv_velocity_eq_comp hc hφ] at h
  refine hcancel (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) q 0) _ ?_ h
  rw [← hq.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (hq.mfderivToContinuousLinearEquiv (by simp)).surjective

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- A vector killed by a functional that does not kill another is independent of it. -/
theorem im_conj_mul_ne_zero {L : ℂ →L[ℝ] ℝ} {v w : ℂ} (hv : L v ≠ 0) (hw : L w = 0)
    (hw0 : w ≠ 0) : (conj v * w).im ≠ 0 := fun h => by
  have h' : v.re * w.im - v.im * w.re = 0 := by simpa [Complex.mul_im, sub_eq_add_neg] using h
  have h1 : Complex.normSq w • v = (conj w * v).re • w := by
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.normSq_apply,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
    · linear_combination w.im * h'
    · linear_combination -w.re * h'
  have h2 := congrArg L h1
  rw [map_smul, map_smul, hw, smul_zero, smul_eq_mul] at h2
  exact (mul_eq_zero.1 h2).elim (fun h => hw0 (Complex.normSq_eq_zero.1 h)) hv

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]

/-- A map of positive Jacobian takes a non-zero velocity to a non-zero one, and independent
velocities to independent ones. -/
theorem transverse_image {g : X → Z} {a b : Circle → X} (ha : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) {s t : Circle} (hst : a s = b t)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (a s))
    (hd : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (a s) : ℂ →L[ℝ] ℂ).det)
    (h : (conj (velocity a s) * velocity b t).im ≠ 0) :
    (conj (velocity (g ∘ a) s) * velocity (g ∘ b) t).im ≠ 0 := by
  rw [FloerAnalysis.MOV.velocity_comp_at ha hg,
    FloerAnalysis.MOV.velocity_comp_at hb (hst ▸ hg), ← hst]
  exact fun h0 => mul_ne_zero hd.ne' h
    ((FloerAnalysis.MOV.im_conj_mul_apply
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (a s) : ℂ →L[ℝ] ℂ) _ _).symm.trans h0)

/-- A map of positive Jacobian takes a non-zero velocity to a non-zero one. -/
theorem velocity_image_ne_zero {g : X → Z} {a : Circle → X} (ha : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    {s : Circle} (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (a s))
    (hd : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (a s) : ℂ →L[ℝ] ℂ).det) (h : velocity a s ≠ 0) :
    velocity (g ∘ a) s ≠ 0 := by
  rw [FloerAnalysis.MOV.velocity_comp_at ha hg]
  set T : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (a s)
  intro h0
  have h1 := FloerAnalysis.MOV.im_conj_mul_apply T (velocity a s) (Complex.I * velocity a s)
  rw [show T (velocity a s) = 0 from h0, map_zero, zero_mul, Complex.zero_im,
    show (conj (velocity a s) * (Complex.I * velocity a s)).im = Complex.normSq (velocity a s) by
      simp [Complex.normSq_apply]] at h1
  exact mul_ne_zero hd.ne' (fun hn => h (Complex.normSq_eq_zero.1 hn)) h1.symm

/-- A curve in the zero set of a function is transverse to one along which the function is
regular. -/
theorem transverse_of_zero {a b : Circle → X} (ha : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) {s t : Circle} (hst : a s = b t) {φ : X → ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (a s))
    (hreg : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (φ ∘ a) s ≠ 0) (hzero : φ ∘ b =ᶠ[𝓝 t] fun _ => 0)
    (hb0 : velocity b t ≠ 0) : (conj (velocity a s) * velocity b t).im ≠ 0 := by
  refine im_conj_mul_ne_zero (L := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (a s))
    (fun h => hreg ((mfderiv_velocity_eq_zero_iff ha hφ).1 h)) ?_ hb0
  rw [hst]
  refine (mfderiv_velocity_eq_zero_iff hb (hst ▸ hφ)).2 ?_
  exact hzero.mfderiv_eq.trans mfderiv_const

end Curves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Q : DecomposingSurface γ → Prop}

/-- **The first stage.**  A diagram adapted to a surface with the property, whose circles cross the
edges, gives a stage, with a generator if the diagram has one. -/
theorem exists_firstStage {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
    {S : DecomposingSurface γ} (ha : D.IsAdaptedTo C S) (hcr : D.CrossesEdges C)
    (hgen : Nonempty D.Generator) (hQ : Q S) :
    ∃ (F : Frame M) (s : Stage F Q), Nonempty s.diagram.Generator := by
  obtain ⟨p₀, -⟩ := C.nonempty_outside
  have : Nonempty D.Surface := ⟨p₀⟩
  have := D.secondCountableTopology_surface
  -- the pushed copy in the double and the added curves
  obtain ⟨G, -⟩ := exists_straightEnds ha
  obtain ⟨Y, _, _, _, _, ⟨d⟩⟩ := exists_doubledCollars G.collars
  have L : ∀ i, CornerLayout (fun c => G.line c i) (G.inside i) := fun i =>
    (exists_cornerLayout (fun c => G.line c i) (G.injOn i) (G.disjoint_line i)
      (G.isOpen_inside i) (G.periodic_inside i) (G.frontier_inside i)
      (G.interior_closure_inside i)).some
  choose n k hk hks hu hend using exists_completedEdges G d
  obtain ⟨num, added, pad, free, hfam, hsm, hcross, hpad, hedge, hdips, hfree⟩ :=
    exists_addedCurves d L hk hks hu hend
  set Φ := pushedCopy d fun i => (L i).dip
  have hdip : ∀ i, IsDip (L i).dip := fun i => (L i).isDip
  have hline : ∀ i c, ∀ a ∈ G.line c i, (L i).dip 0 a = 0 := fun i c => (L i).dip_line c
  have hΦ : IsOpenEmbedding Φ := isOpenEmbedding_pushedCopy d hdip
  have : Nonempty Y := ⟨Φ p₀⟩
  -- a connected surface around both
  set Q₀ : Set Y := closure (range Φ) ∪ ⋃ (c) (i), range (added c i) with hQ₀
  have hQ₀c : IsClosed Q₀ := isClosed_closure.union (isClosed_iUnion_of_finite fun c =>
    isClosed_iUnion_of_finite fun i => (isCompact_range ((hfam c).continuous i)).isClosed)
  have hfreeQ : ∀ i, d.band i ((-(3 / 4) : ℝ) + (free i : ℂ) * Complex.I) ∉ Q₀ := by
    rintro i (hcl | hU)
    · set w : ℂ := ((-(3 / 4) : ℝ) : ℂ) + (free i : ℂ) * Complex.I
      set U : Set ℂ := {z | z.re ∈ Ioo (1 / 2) 1}
      have hUs : U ⊆ Surface.collarStrip := fun z hz => ⟨by linarith [hz.1], hz.2⟩
      have ho : IsOpen (d.τ ⁻¹' (d.j '' (G.collars.map i '' U))) :=
        (d.isOpenEmbedding.isOpenMap _ (G.collars.isOpen_image
          (isOpen_Ioo.preimage Complex.continuous_re) hUs i)).preimage d.contMDiff_τ.continuous
      have hw : w ∈ bandStrip := by show |w.re| < 1; norm_num [w]
      have hmem : d.band i w ∈ d.τ ⁻¹' (d.j '' (G.collars.map i '' U)) := by
        have hm : -conj w ∈ U := by
          show (-conj w).re ∈ Ioo (1 / 2 : ℝ) 1
          rw [Complex.neg_re, Complex.conj_re]
          norm_num [w]
        exact ⟨_, mem_image_of_mem _ hm, by rw [d.τ_band i w hw, d.band_eq i _ (hUs hm)]⟩
      obtain ⟨y, ⟨_, ⟨u, hu, rfl⟩, hy⟩, hyr⟩ := mem_closure_iff.1 hcl _ ho hmem
      have hu' : -conj u ∈ bandStrip := by
        show |(-conj u).re| < 1
        rw [Complex.neg_re, Complex.conj_re, abs_neg]
        exact collarStrip_subset_bandStrip (hUs hu)
      have hy' : y = d.band i (-conj u) := by
        rw [← d.τ_band i u (collarStrip_subset_bandStrip (hUs hu)), d.band_eq i u (hUs hu), hy,
          d.involutive y]
      have h := (band_mem_range_pushedCopy_iff d hdip i hu').1 (hy' ▸ hyr)
      have := (hdip i).neg_one_lt (-conj u).im
      simp at h this
      linarith [hu.1]
    · exact hfree i hU
  obtain ⟨Z, _, _, _, _, _, κ, hκ'⟩ :=
    exists_connectedClosure d D.not_isCompact_connectedComponent free hQ₀c hfreeQ
  have hκ := hκ' inferInstance
  have hsrc : ∀ p, Φ p ∈ κ.source := fun p =>
    hκ.subset_source (Or.inl (subset_closure (mem_range_self p)))
  have hasrc : ∀ c i s, added c i s ∈ κ.source := fun c i s =>
    hκ.subset_source (Or.inr (mem_iUnion₂.2 ⟨c, i, mem_range_self s⟩))
  have hκd : ∀ y ∈ κ.source, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ y := fun y hy =>
    (hκ.contMDiffOn.1.contMDiffAt (κ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hκdet : ∀ y ∈ κ.source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ y : ℂ →L[ℝ] ℂ).det :=
    fun y hy => FloerAnalysis.BP.det_mfderiv_pos_of_complex
      ((hκ.mdifferentiableOn y hy).mdifferentiableAt (κ.open_source.mem_nhds hy))
      (OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
        ⟨hκ.mdifferentiableOn, hκ.mdifferentiableOn_symm⟩ hy)
  -- the surface of the diagram in the connected one
  set g : D.Surface → Z := κ ∘ Φ
  have hgs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g :=
    hκ.contMDiffOn.1.comp_contMDiff (contMDiff_pushedCopy d hdip) hsrc
  have hgi : Injective g := fun p q h => hΦ.injective (κ.injOn (hsrc p) (hsrc q) h)
  have hgdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g p : ℂ →L[ℝ] ℂ).det := fun p => by
    rw [FloerAnalysis.det_mfderiv_comp (hκd _ (hsrc p))
      ((contMDiff_pushedCopy d hdip).mdifferentiable (by simp) p)]
    exact mul_pos (hκdet _ (hsrc p)) (det_pushedCopy_pos d hdip p)
  obtain ⟨eg, hegs, hegc, hegsm, hegd⟩ :=
    FloerAnalysis.exists_openPartialHomeomorph_of_det_pos isOpen_univ hgs.contMDiffOn hgi.injOn
      fun p _ => hgdet p
  have hleft : ∀ p, eg.symm (g p) = p := fun p => hegc ▸ eg.left_inv (hegs ▸ mem_univ p)
  have htgt : eg.target = range g := by
    rw [← eg.image_source_eq_target, hegs, image_univ, hegc]
  let U : TopologicalSpace.Opens Z := ⟨eg.target, eg.open_target⟩
  let e : U ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface :=
    { toFun := fun x => eg.symm x.1
      invFun := fun p => ⟨g p, show g p ∈ eg.target from htgt ▸ mem_range_self p⟩
      left_inv := fun x => Subtype.ext ((congrFun hegc _).symm.trans (eg.right_inv x.2))
      right_inv := hleft
      contMDiff_toFun := hegsm.comp_contMDiff contMDiff_subtype_val fun x => x.2
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).1 hgs }
  have hedet : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det := fun x => by
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eg.symm ∘ Subtype.val) x : ℂ →L[ℝ] ℂ).det
    rw [FloerAnalysis.det_mfderiv_comp
      ((hegsm.contMDiffAt (eg.open_target.mem_nhds x.2)).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) x)]
    refine mul_pos (hegd _ x.2) (lt_of_lt_of_eq one_pos ?_)
    rw [Manifold.mfderiv_opens_subtype_val]
    exact LinearMap.det_id.symm
  obtain ⟨D₂, hsize, f, C₂, hf, hfld, had, -, hgen₂, hincl, hlow, hupp, hreg, hA, hB⟩ :=
    exists_reparametrised ha e hedet
  have hfe : ∀ p, g (e (f p)) = (f p : Z) := fun p =>
    congrArg Subtype.val (e.left_inv (f p))
  -- the curves in the connected surface
  set A : Bool → Fin num → Circle → Z := fun c i => κ ∘ added c i
  have hac : ∀ c i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (added c i) := fun c i =>
    contMDiff_of_smooth_angle (hsm c i)
  have hAc : ∀ c i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A c i) := fun c i =>
    hκ.contMDiffOn.1.comp_contMDiff (hac c i) (hasrc c i)
  have hAE : ∀ c, range g ∩ ⋃ i, range (A c i) = g '' edgeOf C c := fun c => by
    show range (κ ∘ Φ) ∩ ⋃ i, range (κ ∘ added c i) = _
    simp only [range_comp, ← image_iUnion]
    rw [← κ.injOn.image_inter (range_subset_iff.2 hsrc)
      (iUnion_subset fun i => range_subset_iff.2 (hasrc c i)), hedge c, ← image_comp]
  let circ : Bool → Fin D₂.size → Circle → D.Surface := fun c k =>
    bif c then D.upper (Fin.cast hsize k) else D.lower (Fin.cast hsize k)
  have hcfam : ∀ c, IsCurveFamily fun k : Fin D.size => bif c then D.upper k else D.lower k := by
    intro c
    cases c
    exacts [D.isCurveFamily_lower, D.isCurveFamily_upper]
  have hcs : ∀ c k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (circ c k) := by
    rintro (_ | _) k
    exacts [(D.lower_isSmoothEmbedding _).contMDiff, (D.upper_isSmoothEmbedding _).contMDiff]
  have hcircE : ∀ c k, Disjoint (range (circ c k)) (edgeOf C c) := by
    rintro (_ | _) k
    exacts [ha.disjoint_lower _, ha.disjoint_upper _]
  -- a circle crosses the completed edges that it may meet
  have hmixed : ∀ c k i s t, g (circ c k s) = A (!c) i t →
      (conj (velocity (g ∘ circ c k) s) * velocity (A (!c) i) t).im ≠ 0 := by
    intro c k i s t hst
    obtain ⟨q, hq, hqe⟩ : g (circ c k s) ∈ g '' edgeOf C (!c) :=
      hAE (!c) ▸ ⟨mem_range_self _, mem_iUnion.2 ⟨i, t, hst.symm⟩⟩
    obtain rfl := hgi hqe
    obtain ⟨φ, hφ, hφE, hφd⟩ := hcr (circ c k) (edgeOf C (!c))
      (by cases c
          exacts [Or.inl ⟨⟨_, rfl⟩, rfl⟩, Or.inr ⟨⟨_, rfl⟩, rfl⟩]) s hq
    have hgt : g (circ c k s) ∈ eg.target := htgt ▸ mem_range_self _
    refine transverse_of_zero (φ := φ ∘ eg.symm) (hgs.comp (hcs c k)) (hAc _ i) hst ?_ ?_ ?_ ?_
    · exact MDifferentiableAt.comp _ (by
        show MDifferentiableAt _ _ φ (eg.symm (g (circ c k s)))
        rw [hleft]
        exact hφ.mdifferentiableAt (by simp))
        ((hegsm.contMDiffAt (eg.open_target.mem_nhds hgt)).mdifferentiableAt (by simp))
    · rwa [show (φ ∘ eg.symm) ∘ (g ∘ circ c k) = φ ∘ circ c k from
        funext fun u => congrArg φ (hleft _)]
    · have hev : ∀ᶠ u in 𝓝 t, A (!c) i u ∈ eg.target :=
        (hAc (!c) i).continuous.continuousAt.preimage_mem_nhds
          (eg.open_target.mem_nhds (hst ▸ hgt))
      have htend : Tendsto (fun u => eg.symm (A (!c) i u)) (𝓝 t) (𝓝 (circ c k s)) := by
        have h := (eg.continuousAt_symm (hst ▸ hgt)).comp
          ((hAc (!c) i).continuous.continuousAt (x := t))
        simpa only [ContinuousAt, comp_def, ← hst, hleft] using h
      filter_upwards [hev, htend.eventually hφE] with u hu huE
      refine huE.1 ?_
      obtain ⟨q, hq, hqe⟩ : A (!c) i u ∈ g '' edgeOf C (!c) :=
        hAE (!c) ▸ ⟨htgt ▸ hu, mem_iUnion.2 ⟨i, u, rfl⟩⟩
      rwa [← hqe, hleft]
    · exact velocity_image_ne_zero (hac _ i) (hκd _ (hasrc _ _ _)) (hκdet _ (hasrc _ _ _))
        ((hfam _).velocity_ne_zero i t)
  let curve : Bool → Fin (D₂.size + num) → Circle → Z := fun c =>
    Fin.append (fun k => g ∘ circ c k) (A c)
  have hcurvel : ∀ c k, curve c (Fin.castAdd num k) = g ∘ circ c k := fun c k =>
    Fin.append_left _ _ k
  have hcurver : ∀ c i, curve c (Fin.natAdd D₂.size i) = A c i := fun c i =>
    Fin.append_right _ _ i
  have hfine : ∀ c, IsCurveFamily (curve c) := by
    intro c
    have hmeet : ∀ k i, Disjoint (range (g ∘ circ c k)) (range (A c i)) := fun k i => by
      refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      obtain ⟨q, hq, hqe⟩ : g (circ c k s) ∈ g '' edgeOf C c :=
        hAE c ▸ ⟨mem_range_self _, mem_iUnion.2 ⟨i, t, ht⟩⟩
      exact disjoint_left.1 (hcircE c k) (mem_range_self s) (hgi hqe ▸ hq)
    have hdisj : ∀ l l', l ≠ l' → Disjoint (range (curve c l)) (range (curve c l')) := by
      intro l l'
      induction l using Fin.addCases with
      | left k =>
        induction l' using Fin.addCases with
        | left k' =>
          intro hne
          rw [hcurvel, hcurvel, range_comp g, range_comp g]
          refine disjoint_image_of_injective hgi ?_
          have hne' : Fin.cast hsize k ≠ Fin.cast hsize k' := fun h =>
            hne (congrArg _ (Fin.cast_injective _ h))
          cases c
          exacts [D.isCurveFamily_lower.disjoint hne', D.isCurveFamily_upper.disjoint hne']
        | right i' => exact fun _ => by rw [hcurvel, hcurver]; exact hmeet k i'
      | right i =>
        induction l' using Fin.addCases with
        | left k' => exact fun _ => by rw [hcurvel, hcurver]; exact (hmeet k' i).symm
        | right i' =>
          intro hne
          rw [hcurver, hcurver]
          show Disjoint (range (κ ∘ added c i)) (range (κ ∘ added c i'))
          rw [range_comp κ, range_comp κ]
          exact ((hfam c).disjoint fun h => hne (congrArg _ h)).image κ.injOn
            (range_subset_iff.2 (hasrc c i)) (range_subset_iff.2 (hasrc c i'))
    refine ⟨Fin.addCases (fun k => ?_) (fun i => ?_), fun l l' hne => hdisj l l' hne,
      Fin.addCases (fun k => ?_) (fun i => ?_),
      Fin.addCases (fun k s => ?_) (fun i s => ?_)⟩
    · rw [hcurvel]
      exact hgi.comp (by cases c; exacts [D.isCurveFamily_lower.injective _,
        D.isCurveFamily_upper.injective _])
    · rw [hcurver]
      exact fun s t h => (hfam c).injective i (κ.injOn (hasrc c i s) (hasrc c i t) h)
    · rw [hcurvel]
      exact ((hgs.comp (hcs c k)).comp contMDiff_circleExp).of_le (by simp)
    · rw [hcurver]
      exact ((hAc c i).comp contMDiff_circleExp).of_le (by simp)
    · rw [hcurvel]
      refine velocity_image_ne_zero (hcs c k) (hgs.mdifferentiable (by simp) _) (hgdet _) ?_
      cases c
      exacts [D.isCurveFamily_lower.velocity_ne_zero _ s,
        D.isCurveFamily_upper.velocity_ne_zero _ s]
    · rw [hcurver]
      exact velocity_image_ne_zero (hac c i) (hκd _ (hasrc c i s)) (hκdet _ (hasrc c i s))
        ((hfam c).velocity_ne_zero i s)
  have hflip : ∀ u v : ℂ, (conj u * v).im = -(conj v * u).im := fun u v => by
    simp [Complex.mul_im]; ring
  have hcrosses : Crosses (curve false) (curve true) := by
    refine fun l l' => Fin.addCases (fun k => Fin.addCases (fun k' s t h => ?_)
      (fun i' s t h => ?_) l') (fun i => Fin.addCases (fun k' s t h => ?_)
      (fun i' s t h => ?_) l') l
    · rw [hcurvel, hcurvel] at h ⊢
      exact transverse_image (hcs false k) (hcs true k') (hgi h)
        (hgs.mdifferentiable (by simp) _) (hgdet _) (D.transverse _ _ s t (hgi h))
    · rw [hcurvel, hcurver] at h ⊢
      exact hmixed false k i' s t h
    · rw [hcurver, hcurvel] at h ⊢
      refine fun h0 => hmixed true k' i t s h.symm ?_
      rw [hflip]
      exact neg_eq_zero.2 h0
    · rw [hcurver, hcurver] at h ⊢
      have he : added false i s = added true i' t := κ.injOn (hasrc _ _ _) (hasrc _ _ _) h
      exact transverse_image (hac false i) (hac true i') he (hκd _ (hasrc _ _ _))
        (hκdet _ (hasrc _ _ _)) (hcross i i' s t he)
  -- the region
  have hedges : ∀ c, edgeOf C c ⊆ frontier C.region := fun c p hp => by
    rw [ha.frontier_eq]
    cases c
    exacts [Or.inr hp, Or.inl hp]
  set K : Set Y := closure (Φ '' C.region)
  have hKsrc : K ⊆ κ.source := fun y hy =>
    hκ.subset_source (Or.inl (closure_mono (image_subset_range _ _) hy))
  set R : Set Z := closure (g '' C.region)
  have hRK : R ⊆ κ '' K := closure_minimal
    (fun _ ⟨p, hp, hz⟩ => hz ▸ ⟨Φ p, subset_closure (mem_image_of_mem _ hp), rfl⟩)
    ((isClosed_closure.isCompact.image_of_continuousOn (κ.continuousOn.mono hKsrc)).isClosed)
  have hgint : g '' interior C.region ⊆ interior R := by
    refine interior_maximal ((image_mono interior_subset).trans subset_closure) ?_
    rw [← hegc]
    exact eg.isOpen_image_of_subset_source isOpen_interior (hegs ▸ subset_univ _)
  let F : Frame M :=
    { Closed := Z
      surface := range g
      isOpen_surface := htgt ▸ eg.open_target
      embedding := D.inclusion ∘ eg.symm
      num := num
      added := A
      contMDiff_added := fun c i => (hAc c i).comp contMDiff_circleExp
      pad := κ ∘ pad
      pad_mem := fun c i => by
        obtain ⟨s, hs⟩ := hpad c i
        exact ⟨s, congrArg κ hs⟩
      pad_notMem := fun i hi => by
        have hmem : ∀ c, κ (pad i) ∈ g '' edgeOf C c := fun c => hAE c ▸ ⟨hi, mem_iUnion.2 ⟨i, by
          obtain ⟨s, hs⟩ := hpad c i
          exact ⟨s, congrArg κ hs⟩⟩⟩
        obtain ⟨p, hp, hpe⟩ := hmem true
        obtain ⟨q, hq, hqe⟩ := hmem false
        exact disjoint_left.1 C.disjoint_edges hp (hgi (hqe.trans hpe.symm) ▸ hq)
      crossing_notMem := fun i j y ⟨hy, hy'⟩ hys => by
        obtain ⟨p, hp, hpe⟩ : y ∈ g '' edgeOf C true := hAE true ▸ ⟨hys, mem_iUnion.2 ⟨j, hy'⟩⟩
        obtain ⟨q, hq, hqe⟩ : y ∈ g '' edgeOf C false := hAE false ▸ ⟨hys, mem_iUnion.2 ⟨i, hy⟩⟩
        exact disjoint_left.1 C.disjoint_edges hp (hgi (hqe.trans hpe.symm) ▸ hq)
      region := R
      isClosed_region := isClosed_closure
      subset_closure_interior := closure_minimal (by
        rw [← ha.closure_interior]
        exact (image_closure_subset_closure_image hgs.continuous).trans (closure_mono hgint))
        isClosed_closure
      frontier_region := fun z hz => by
        obtain ⟨hz', hzi⟩ := hz
        rw [closure_closure] at hz'
        obtain ⟨y, hy, rfl⟩ := hRK hz'
        have hmem : y ∈ ⋃ (c) (i), range (added c i) := by
          rcases closure_image_region_subset d hdip hy with ⟨p, hp, rfl⟩ | hy'
          · have hpf : p ∈ frontier C.region := ⟨subset_closure hp, fun hpi =>
              hzi (hgint (mem_image_of_mem g hpi))⟩
            have hpc : ∃ c, p ∈ edgeOf C c := by
              rw [ha.frontier_eq] at hpf
              rcases hpf with h | h
              exacts [⟨true, h⟩, ⟨false, h⟩]
            obtain ⟨c, hc⟩ := hpc
            exact mem_iUnion.2 ⟨c, ((hedge c).symm.subset (mem_image_of_mem _ hc)).2⟩
          · exact hdips hy'
        obtain ⟨c, i, s, rfl⟩ : ∃ c i, y ∈ range (added c i) := by simpa using hmem
        exact mem_iUnion₂.2 ⟨c, i, s, rfl⟩
      disjoint_interior := fun c i => disjoint_left.2 fun z hz ⟨s, hs⟩ => by
        subst hs
        have hy : added c i s ∈ interior K := by
          refine mem_interior.2 ⟨κ.source ∩ κ ⁻¹' interior R, fun y hy => ?_,
            κ.continuousOn.isOpen_inter_preimage κ.open_source isOpen_interior,
            hasrc c i s, hz⟩
          obtain ⟨y', hy', he⟩ := hRK (interior_subset hy.2)
          exact κ.injOn (hKsrc hy') hy.1 he ▸ hy'
        rw [interior_closure_image_region d hdip] at hy
        obtain ⟨p, hp, hpe⟩ := hy
        obtain ⟨q, hq, hqe⟩ := (hedge c).subset
          ⟨⟨p, hpe⟩, mem_iUnion.2 ⟨i, mem_range_self s⟩⟩
        exact (hedges c (hΦ.injective (hqe.trans hpe.symm) ▸ hq)).2 hp }
  have himg : ∀ X : Set D₂.Surface, (fun p => (f p : Z)) '' X = g '' ((e ∘ f) '' X) := fun X => by
    rw [← image_comp]
    exact image_congr fun p _ => (hfe p).symm
  refine ⟨F, {
    diagram := D₂
    cut := C₂
    decomposing := S
    adapted := had
    keeps := hQ
    inclusion := fun p => (f p : Z)
    injective := Subtype.val_injective.comp hf.injective
    isLocalDiffeomorph := fun p => IsLocalDiffeomorphAt.comp 𝓘(ℂ, ℂ) Z (hfld p)
      (Manifold.isLocalDiffeomorph_subtype_val U (f p))
    range_inclusion := by
      show range (Subtype.val ∘ f) = range g
      rw [hf.surjective.range_comp, Subtype.range_coe, ← htgt]
      rfl
    embedding_inclusion := fun p => hincl p
    closure_region := by rw [himg, hreg]
    image_edgeA := by rw [himg, hA]; exact (hAE true).symm
    image_edgeB := by rw [himg, hB]; exact (hAE false).symm
    fine := ⟨curve, hfine, hcrosses⟩
    fine_lower := fun k t => by
      refine (congrFun (hcurvel false k) t).trans ?_
      exact (congrArg g (hlow k t).symm).trans (hfe _)
    fine_upper := fun k t => by
      refine (congrFun (hcurvel true k) t).trans ?_
      exact (congrArg g (hupp k t).symm).trans (hfe _)
    fine_added := fun c i => hcurver c i }, hgen₂ hgen⟩

end FarFloer.Sutured

end
