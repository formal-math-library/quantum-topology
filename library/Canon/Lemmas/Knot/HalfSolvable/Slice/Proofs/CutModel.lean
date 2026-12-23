/-
The Seifert surface as the cut standard surface, meridians on half of a symplectic frame.
-/
import Canon.Lemmas.Knot.AlexanderOne.Proofs.RealisedMetaboliser
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyDisc

/-!
# The cut model of a surface with a symplectic frame

If a Seifert matrix of `F` has a symplectic frame, a homeomorphism of the cut standard surface onto
`F` carries the bands of meridians to smoothly immersed bands of `F` off the knot, whose middle
circles have the classes of the second half of the frame: their linking numbers with push-offs are
the values of the Seifert matrix.

Route: `Knot.exists_embedding_standardCut_of_frame`.

## Main results

* `Knot.exists_bands_standardCut`: the bands of meridians.
* `Knot.exists_homeomorph_carrier_of_frame`: the homeomorphism.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Matrix
open Surface (StandardCut.carrier standard)

noncomputable section

namespace Knot

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The bands of meridians of a cut model.**  An embedding `j` of the smooth surface `F` onto
the part `x ≤ level` of the standard surface gives a homeomorphism `e` of that part onto `F`,
inverse to `j`, that carries the bands of meridians to immersed bands `σ k` of `F` off the knot. -/
theorem exists_bands_standardCut {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {g : ℕ}
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)))
    (hinj : ∀ x : F, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x))
    (hbd : (𝓡∂ 2).boundary F = Subtype.val ⁻¹' K.carrier)
    {j : F → standard g} (hj : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j) (hje : IsEmbedding j)
    (hjd : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) j x))
    (hjr : range j = {q : standard g |
      (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ Surface.StandardCut.level g})
    (hjb : j '' (𝓡∂ 2).boundary F = {q : standard g |
      (q : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level g}) :
    ∃ (e : StandardCut.carrier g ≃ₜ F) (σ : Fin g → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ x : StandardCut.carrier g, (j (e x) : EuclideanSpace ℝ (Fin 3)) = x) ∧
      (∀ x : StandardCut.carrier g, (e x : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier ↔
        (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level g) ∧
      ∀ k t w (hw : |w| < Surface.StandardSolid.bandWidth g),
        σ k (t, w) = e ⟨Surface.StandardSolid.meridianPoint k t w,
          Surface.StandardSolid.meridianPoint_mem k t hw.le⟩ ∧
        ContDiffAt ℝ ∞ (σ k) (t, w) ∧ Injective (fderiv ℝ (σ k) (t, w)) ∧
        σ k (t, w) ∉ K.carrier := by
  classical
  let e₁ : StandardCut.carrier g ≃ₜ range j :=
    { toFun := fun x => ⟨⟨x, x.2.1⟩, by rw [hjr]; exact x.2.2⟩
      invFun := fun q => ⟨q.1, q.1.2, hjr.subset q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : StandardCut.carrier g ≃ₜ F := e₁.trans hje.toHomeomorph.symm
  have hje' : ∀ x, j (e x) = ⟨x, x.2.1⟩ := fun x =>
    congrArg Subtype.val (hje.toHomeomorph.apply_symm_apply (e₁ x))
  have hboundary : ∀ x : StandardCut.carrier g, (e x : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier ↔
      (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level g := fun x => by
    rw [show ((e x : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier) ↔ e x ∈ (𝓡∂ 2).boundary F by
      rw [hbd]; rfl, ← hje.injective.mem_set_image, hjb, hje']
    rfl
  let σF : Fin g → ℝ × ℝ → F := fun k p =>
    if h : |p.2| < Surface.StandardSolid.bandWidth g then
      e ⟨Surface.StandardSolid.meridianPoint k p.1 p.2,
        Surface.StandardSolid.meridianPoint_mem k p.1 h.le⟩
    else e ⟨Surface.StandardSolid.meridianPoint k 0 0,
      Surface.StandardSolid.meridianPoint_mem k 0
        (by simpa using (Surface.StandardSolid.bandWidth_pos k).le)⟩
  have hσj : ∀ k t w, |w| < Surface.StandardSolid.bandWidth g →
      (j (σF k (t, w)) : EuclideanSpace ℝ (Fin 3)) =
        Surface.StandardSolid.meridianPoint k t w := fun k t w hw => by
    simp only [σF, dif_pos hw, hje']
  refine ⟨e, fun k p => σF k p, fun x => congrArg Subtype.val (hje' x), hboundary,
    fun k t w hw => ?_⟩
  have heq : σF k (t, w) = e ⟨Surface.StandardSolid.meridianPoint k t w,
      Surface.StandardSolid.meridianPoint_mem k t hw.le⟩ := dif_pos hw
  have hoff : (σF k (t, w) : EuclideanSpace ℝ (Fin 3)) ∉ K.carrier := by
    rw [heq, hboundary]
    exact (Surface.StandardSolid.discPoint_zero_lt_level k hw.le _).ne
  have hopen : ∀ᶠ p in 𝓝 (t, w), |p.2| < Surface.StandardSolid.bandWidth g :=
    (isOpen_lt continuous_snd.abs continuous_const).mem_nhds hw
  have hev : (fun p => (j (σF k p) : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 (t, w)]
      fun p => Surface.StandardSolid.meridianPoint k p.1 p.2 := by
    filter_upwards [hopen] with p hp using hσj k p.1 p.2 hp
  have hd := Surface.StandardSolid.contDiffAt_meridianPoint k (t := t) hw.le
  have hjσ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (j ∘ σF k) (t, w) := by
    let U : TopologicalSpace.Opens (ℝ × ℝ) :=
      ⟨{p | |p.2| < Surface.StandardSolid.bandWidth g},
        isOpen_lt continuous_snd.abs continuous_const⟩
    refine (contMDiffAt_subtype_iff (U := U) (x := ⟨(t, w), hw⟩)).1
      (Surface.contMDiff_standard_of_comp_val g ?_).contMDiffAt
    intro p
    refine (contMDiffAt_subtype_iff (U := U)
      (f := fun p => (j (σF k p) : EuclideanSpace ℝ (Fin 3)))).2 ?_
    refine (ContDiffAt.congr_of_eventuallyEq
      (Surface.StandardSolid.contDiffAt_meridianPoint k (t := p.1.1) (le_of_lt p.2)) ?_).contMDiffAt
    filter_upwards [U.isOpen.mem_nhds p.2] with q hq using hσj k q.1 q.2 hq
  have hσ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (σF k) (t, w) :=
    Surface.contMDiffAt_of_comp_embedding hj hjd
      (hje.isInducing.continuousAt_iff.2 hjσ.continuousAt) (fun h => hoff (by
        rw [hbd] at h
        exact h)) hjσ
  have hval := (hsd.contMDiff (σF k (t, w))).comp (t, w) hσ
  refine ⟨congrArg Subtype.val heq, hval.contDiffAt, ?_, hoff⟩
  have hmd := hσ.mdifferentiableAt (by simp)
  have hσinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (σF k) (t, w)) := by
    intro u v huv
    refine Surface.StandardSolid.injective_fderiv_meridianPoint k (t := t) hw.le ?_
    have hchain := mfderiv_comp (t, w)
      ((Surface.contMDiff_standard_val g).mdifferentiableAt (by simp))
      (hjσ.mdifferentiableAt (by simp))
    have hchain' := mfderiv_comp (t, w) (hj.mdifferentiableAt (by simp)) hmd
    rw [← hev.fderiv_eq, ← mfderiv_eq_fderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((Subtype.val : standard g → _) ∘ j ∘ σF k) (t, w) u =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((Subtype.val : standard g → _) ∘ j ∘ σF k) (t, w) v
    rw [hchain, hchain']
    simp only [ContinuousLinearMap.comp_apply, huv]
  rw [← mfderiv_eq_fderiv]
  change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    ((Subtype.val : F → EuclideanSpace ℝ (Fin 3)) ∘ σF k) (t, w))
  rw [mfderiv_comp (t, w) (hsd.contMDiff.mdifferentiableAt (by simp)) hmd]
  exact (hinj _).comp hσinj

/-- **The cut model.**  Let a Seifert matrix `S` of a Seifert surface have a frame `R` on which
`S - Sᵀ` is standard symplectic.  A homeomorphism `e` of the cut standard surface onto the Seifert
surface carries the section `x = level` onto the knot and the bands of meridians to immersed bands
`σ k`, whose middle circles have the linking numbers of the second half of the frame with the
push-offs of one another. -/
theorem exists_homeomorph_carrier_of_frame
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hor : IsSeifertMatrix.IsOrientedSurface K F ν) {g : ℕ} (hg : Surface.IsOfType F g 1 0)
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hon : IsSeifertMatrix.OnSurface F ν S)
    (R : Matrix (Fin r) (Fin g ⊕ Fin g) ℤ)
    (hR : Rᵀ * (S - Sᵀ) * R = Matrix.fromBlocks 0 1 (-1) 0) :
    ∃ (e : StandardCut.carrier g ≃ₜ F) (σ : Fin g → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ x : StandardCut.carrier g, (e x : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier ↔
        (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level g) ∧
      (∀ k t w (hw : |w| < Surface.StandardSolid.bandWidth g),
        σ k (t, w) = e ⟨Surface.StandardSolid.meridianPoint k t w,
          Surface.StandardSolid.meridianPoint_mem k t hw.le⟩ ∧
        ContDiffAt ℝ ∞ (σ k) (t, w) ∧ Injective (fderiv ℝ (σ k) (t, w)) ∧
        σ k (t, w) ∉ K.carrier) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i k,
        curveLinkingNumber (fun t => σ i (t, 0))
          (IsSeifertMatrix.pushOff ν ε fun t => σ k (t, 0)) = (Rᵀ * S * R).toBlocks₂₂ i k := by
  classical
  obtain ⟨cs, hm, hsd, hinj, hbd, j, c, hj, hje, hjd, hjr, hjb, hinr, -, -, -, hlk⟩ :=
    exists_embedding_standardCut_of_frame hor hg hon R hR
  let _ := cs
  have : IsManifold (𝓡∂ 2) ∞ F := hm
  obtain ⟨e, σ, hje', hboundary, hσ⟩ := exists_bands_standardCut hsd hinj hbd hj hje hjd hjr hjb
  refine ⟨e, σ, hboundary, hσ, ?_⟩
  have hmid : ∀ k t, σ k (t, 0) = c (.inr k) (Circle.exp t) := fun k t => by
    have h0 : |(0 : ℝ)| < Surface.StandardSolid.bandWidth g := by
      simpa using Surface.StandardSolid.bandWidth_pos k
    rw [(hσ k t 0 h0).1]
    refine congrArg Subtype.val (hje.injective (Subtype.ext ?_))
    rw [hje', hinr]
    exact Surface.StandardSolid.discPoint_eq_ovalPoint k _
  filter_upwards [hlk] with ε hε i k
  simp only [hmid]
  exact hε _ _

end Knot
