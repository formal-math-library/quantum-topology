/-
The ribbon graph of a network on the sphere with two bulk insertions, in the shell.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereFields.Diagram
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereFields.Ends

/-!
# The ribbon graph in the shell

A network of the construction on the sphere with two bulk insertions which is drawn over the plane
gives a ribbon graph in the shell, with the figure of the network.  The shell with this graph is a
cobordism of the construction.

## Main results

* `FurtherTheory.FRSCorrelator.PlaneDrawing.isFRSCobordism`: the cobordism.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB DGGPR CGP.UnitBall
open DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DefectTQFT.FRS.SphereSketch hiding level
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

open SphereFields

/-- Two coloured points over the sheet with two vectors are equal when points and vectors are. -/
theorem sheetPoint_ext {C : Type u} {x x' : Sheet × ℝ} (h : x = x')
    {v v' n n' : EuclideanSpace ℝ (Fin 2) × ℝ} (hv : v = v') (hn : n = n') (c : C) :
    (⟨x, (v, n, c)⟩ : Σ x : Sheet × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) = ⟨x', (v', n', c)⟩ := by
  subst h hv hn
  rfl

/-- The differential of the folded slab, read over the sheet. -/
theorem mfderiv_readShell {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (v : ℝ × ℝ × ℝ) :
    (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) readShell (shellChart (fold p))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) shellChart (fold p) (fderiv ℝ fold p v)) :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay p v := by
  have h1 := (contMDiff_readShell.mdifferentiableAt (by simp)
    (x := shellChart (fold p))).hasMFDerivAt
  have h2 := ((contMDiffAt_shellChart hp).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := (contDiff_fold.differentiable (by simp) p).hasFDerivAt.hasMFDerivAt
  have h4 := (h1.comp _ h2).comp p h3
  have he : lay =ᶠ[𝓝 p] (readShell ∘ shellChart) ∘ fold := by
    filter_upwards [isOpen_slab.mem_nhds hp] with x hx
    exact ((congrArg readShell (shellChart_fold hx)).trans (readShell_shellPt hx)).symm
  exact (DFunLike.congr_fun (h4.congr_of_eventuallyEq he).mfderiv v).symm

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  {φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A} {hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)}
  {N : Network (spherePair φ hφ)}

namespace PlaneDrawing

variable (P : PlaneDrawing N)

/-- A point of a ribbon inside the cube comes from the slab. -/
theorem core_mem_slab (hN : N.IsFRS (sphereDouble φ hφ)) {n : Fin N.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : fold (P.core n s) ∈ openCube) : P.core n s ∈ slab := by
  refine mem_slab (lt_of_le_of_ne (P.abs_height_le hN hs) fun h1 => ?_) (P.core_mem n s hs)
  exact h.2.2.ne (fold_of_face h1)

/-- The ribbon graph in the shell. -/
def graph (hN : N.IsFRS (sphereDouble φ hφ)) :
    CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C)) (S' := doubleSurface l r)
      shell where
  bottom := Boundary.empty
  top := columnEnds l r
  diagram := P.diagram hN
  nhd := tubeNhd
  chart _ := shellChart
  isOpen_nhd := isOpen_tubeNhd
  support_subset_nhd := by
    rintro p ⟨hp | hp, hcube⟩
    · obtain ⟨_, ⟨n, rfl⟩, s, hs, rfl⟩ := hp
      exact fold_mem_tubeNhd (P.core_mem_slab hN hs hcube)
    · obtain ⟨_, ⟨c, rfl⟩, q, hq, rfl⟩ := hp
      exact fold_mem_tubeNhd (P.square_mem_slab c hq)
  contMDiffOn_chart _ := contMDiffOn_shellChart
  injOn_chart _ := injOn_shellChart
  preservesAt_chart _ _ hp := preservesAt_shellChart hp
  bottom_end _ ha := ha.elim
  marks_bottom _ hp := hp.elim
  top_end := by
    rintro _ ⟨⟨b, above⟩, rfl⟩
    exact ⟨doubleMark l r b above, (mem_marks_iff l r _).2 ⟨b, above, rfl⟩, nonempty_tubeNhd,
      isProductEnd_shellChart l r b above⟩
  marks_top p hp := by
    obtain ⟨b, above, rfl⟩ := (mem_marks_iff l r p).1 hp
    exact ⟨_, ⟨(b, above), rfl⟩, nonempty_tubeNhd, isProductEnd_shellChart l r b above⟩

/-- A ribbon point of the graph, read over the sheet, is one of the network. -/
theorem read_strand (n : Fin N.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hp : P.core n s ∈ slab) (a b c : ℝ) (X : C) :
    (⟨readShell (shellChart (fold (P.core n s))),
      mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) readShell (shellChart (fold (P.core n s)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) shellChart (fold (P.core n s))
          ((a * outward (N.graph.dir n)) • deriv (fold ∘ P.core n) s)),
      mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) readShell (shellChart (fold (P.core n s)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) shellChart (fold (P.core n s))
          (b • fderiv ℝ fold (P.core n s) (P.normal n s) + c • deriv (fold ∘ P.core n) s)), X⟩ :
      Σ x : Sheet × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) =
      ⟨N.strand n s, a • curveVelocity (N.strand n) s,
        b • N.framing n s + c • curveVelocity (N.strand n) s, X⟩ := by
  refine sheetPoint_ext ((congrArg readShell (shellChart_fold hp)).trans
    ((readShell_shellPt hp).trans (congrFun (P.strand_eq n) s).symm)) ?_ ?_ X
  · rw [deriv_fold_comp (P.contDiff_core n), N.dir_eq, show outward true = 1 from rfl, mul_one,
      ← map_smul, P.curveVelocity_eq n hs]
    exact (mfderiv_readShell hp _).trans (map_smul _ _ _)
  · rw [deriv_fold_comp (P.contDiff_core n), ← map_smul, ← map_smul, ← map_add,
      P.curveVelocity_eq n hs, P.framing_eq]
    exact (mfderiv_readShell hp _).trans ((map_add _ _ _).trans
      (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _)))

/-- **The shell with the graph is a cobordism of the construction.** -/
theorem isFRSCobordism (hN : N.IsFRS (sphereDouble φ hφ)) :
    IsFRSCobordism (sphereDouble φ hφ) ⟨shell, P.graph hN, 0⟩ := by
  refine ⟨rfl, readShell, N, isConnectingManifold_shell_spherePair φ hφ, hN, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨_, hz, rfl⟩
      obtain ⟨h, w, ⟨n, s, hs, a, ha, b, hb, c, rfl⟩, hc, rfl⟩ :=
        ((P.graph hN).mem_figure_fst_iff _).1 hz
      have hp := P.core_mem_slab hN hs hc
      refine ⟨n, s, hs, ?_, a, ha, b, hb, c, P.read_strand n hs hp a b c _⟩
      refine lt_of_eq_of_lt (congrArg (fun t : ℝ => t ^ 2) (P.height_eq n s)) ?_
      exact (sq_lt_one_iff_abs_lt_one _).2 (by simpa [tubeCoord_apply] using hp.1)
    · rintro ⟨n, s, hs, hlt, a, ha, b, hb, c, rfl⟩
      rw [P.height_eq] at hlt
      have hp : P.core n s ∈ slab :=
        mem_slab ((sq_lt_one_iff_abs_lt_one _).1 hlt) (P.core_mem n s hs)
      exact ⟨_, ((P.graph hN).mem_figure_fst_iff _).2 ⟨nonempty_tubeNhd, _,
        ⟨n, s, hs, a, ha, b, hb, c, rfl⟩, fold_mem_openCube hp, rfl⟩,
        P.read_strand n hs hp a b c _⟩
  · have hc : ∀ c : Fin N.graph.coupons,
        readShell ∘ shellChart ∘ unitSquare.domRestrict ((P.diagram hN).plaque c) =
          fun q : unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ)) := fun c => funext fun q => by
      have hq := P.square_mem_slab c q.2
      refine (congrArg readShell (shellChart_fold hq)).trans ((readShell_shellPt hq).trans ?_)
      exact Prod.ext (congrFun (P.plaque_eq c) q).symm rfl
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h, _, ⟨c, rfl⟩, h1, h2⟩ := ((P.graph hN).mem_figure_snd_iff z).1 hz
      exact ⟨c, h1, hc c ▸ h2.comp_left readShell⟩
    · rintro ⟨c, h1, ρ, hρ, hb⟩
      refine ⟨(shellChart ∘ unitSquare.domRestrict ((P.diagram hN).plaque c) ∘ ρ, w.2),
        ((P.graph hN).mem_figure_snd_iff _).2 ⟨nonempty_tubeNhd, _, ⟨c, rfl⟩, h1, ρ,
          fun _ => rfl, hb⟩, Prod.ext (funext fun q => ?_) rfl⟩
      exact (congrFun (hc c) (ρ q)).trans (hρ q).symm

end PlaneDrawing

end FurtherTheory.FRSCorrelator

end
