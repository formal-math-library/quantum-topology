/-
Discs in the image of the map from the split model, as pairs of a disc of the surface and one of
the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Theta
import Canon.Lemmas.FloerAnalysis.Stab.SplitTriangles
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkedStructure

/-!
# Discs of the split model as pairs

A map of the disc with values in the image of the map `Θ` of a long neck is the image of a map into
the symmetric product of the surface and one into the torus.  When `Θ` carries the products of
structures with the torus to the structures on the model, it solves their equation exactly when the
first part solves the equation of the structures of the surface, scaled by the cut-off, and the
second part is holomorphic.

## Main definitions

* `FurtherProofs.NeckTriangles.IsFamilyDisc`: solutions of the equation of a family.
* `FurtherProofs.NeckTriangles.IsPairDisc`: a map of the disc as a pair.

## Main results

* `FurtherProofs.NeckTriangles.exists_isPairDisc`: a map into the image is a pair.
* `FurtherProofs.NeckTriangles.IsPairDisc.isFamilyDisc_iff`: the equation of a pair.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

section Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E M']

/-- The map `u` of the closed disc is smooth on the open disc and solves there the equation of the
family `F` of endomorphisms of the tangent spaces. -/
def IsFamilyDisc (F : ℂ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (u : C(closedBall (0 : ℂ) 1, M)) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (ball 0 1) ∧
    ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z Complex.I =
      F z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z (1 : ℂ))

variable {F G : ℂ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F' : ℂ → ∀ x : M', TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {u : C(closedBall (0 : ℂ) 1, M)} {u' : C(closedBall (0 : ℂ) 1, M')}

/-- The equation depends on the structures over the open disc only. -/
theorem isFamilyDisc_congr (h : ∀ z ∈ ball (0 : ℂ) 1, ∀ x, F z x = G z x) :
    IsFamilyDisc F u ↔ IsFamilyDisc G u :=
  and_congr_right' (forall₂_congr fun z hz => by rw [h z hz])

/-- **Solutions are carried to solutions**, and back, by a map between open sets that carries one
family to the other. -/
theorem isFamilyDisc_iff_of_intertwines {T : OpenPartialHomeomorph M M'}
    (hd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T T.source)
    (hd' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T.symm T.target)
    (hF : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ T.source, ∀ v : E,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T x (F z x v) = F' z (T x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T x v))
    (hu : ∀ z, u z ∈ T.source) (hu' : ∀ z, u' z = T (u z)) :
    IsFamilyDisc F' u' ↔ IsFamilyDisc F u := by
  have hmem : ∀ z, diskExtension u z ∈ T.source := fun z => by
    simp only [diskExtension]
    split_ifs <;> exact hu _
  have hext : diskExtension u' = fun z => T (diskExtension u z) := by
    funext z
    simp only [diskExtension]
    split_ifs <;> exact hu' _
  have hT : T.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨hd.mdifferentiableOn (by simp), hd'.mdifferentiableOn (by simp)⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u') (ball 0 1) ↔
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (ball 0 1) := by
    rw [hext]
    refine ⟨fun h => ?_, fun h => hd.comp h fun z _ => hmem z⟩
    exact (hd'.comp h fun z _ => T.map_source (hmem z)).congr fun z _ => (T.left_inv (hmem z)).symm
  refine ⟨fun h => ⟨hsm.1 h.1, fun z hz => ?_⟩, fun h => ⟨hsm.2 h.1, fun z hz => ?_⟩⟩
  all_goals
    have hmd := (((by first | exact hsm.1 h.1 | exact h.1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (diskExtension u) (ball 0 1)).contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
        (by simp))
    have hder : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u') z w =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T (diskExtension u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z w) := fun w => by
      rw [hext]
      exact DFunLike.congr_fun (mfderiv_comp z (hT.mdifferentiableAt (hmem z)) hmd) w
    have hF' : ∀ {e e' : E}, e = e' → F' z (diskExtension u' z) e =
        F' z (T (diskExtension u z)) e' := fun he =>
      congrArg₂ (fun (p : M') (w : E) => F' z p w) (congrFun hext z) he
    have hi := hF z hz _ (hmem z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z (1 : ℂ))
  · exact hT.mfderiv_injective (hmem z) ((hder _).symm.trans
      ((h.2 z hz).trans ((hF' (hder _)).trans hi.symm)))
  · exact (hder _).trans ((congrArg _ (h.2 z hz)).trans (hi.trans (hF' (hder _)).symm))

end Equation

variable {X : Type*} [TopologicalSpace X] [Nonempty X] {Y : Type*} [TopologicalSpace Y] {d : ℕ}

/-- The map `u'` of the disc is the image under `Θ` of the pair of `u` and `e`. -/
structure IsPairDisc (Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)) Y)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d))
    (e : C(closedBall (0 : ℂ) 1, AngleTorus)) (u' : C(closedBall (0 : ℂ) 1, Y)) : Prop where
  /-- The values of the pair are in the domain. -/
  mem_source : ∀ z, sumTuple (u z) (e z) ∈ Θ.source
  /-- The values are those of `Θ`. -/
  apply : ∀ z, u' z = Θ (sumTuple (u z) (e z))

variable {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)) Y}
  {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}
  {e f : C(closedBall (0 : ℂ) 1, AngleTorus)} {u' : C(closedBall (0 : ℂ) 1, Y)}

/-- The tuples with one point in the torus, as a product. -/
theorem exists_sumTuple_symm : ∃ G : OpenPartialHomeomorph (SymmetricProductSpace X d × AngleTorus)
    (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)),
    G.source = univ ∧ ∀ p, G p = sumTuple p.1 p.2 := by
  refine ⟨((OpenPartialHomeomorph.refl _).prod (sumNew X)).trans
    (splitChart (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X)), ?_, fun p => rfl⟩
  refine eq_univ_of_forall fun p => ⟨⟨mem_univ _, (sumNew_spec X).2.1 ▸ mem_univ _⟩, ?_⟩
  exact (mem_splitChart_source _ _ _).2 ⟨fun a _ => mem_sumOld_source a, p.2, rfl⟩

/-- A pair of maps gives a map into the tuples with one point in the torus. -/
theorem continuous_sumTuple (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d))
    (e : C(closedBall (0 : ℂ) 1, AngleTorus)) : Continuous fun z => sumTuple (u z) (e z) := by
  obtain ⟨G, hG, hGv⟩ := exists_sumTuple_symm (X := X) (d := d)
  simp_rw [← hGv (_, _)]
  exact G.continuousOn.comp_continuous (u.continuous.prodMk e.continuous) fun z => hG ▸ mem_univ _

/-- A pair with values in the domain has an image. -/
theorem exists_isPairDisc_image (h : ∀ z, sumTuple (u z) (e z) ∈ Θ.source) :
    ∃ u', IsPairDisc Θ u e u' :=
  ⟨⟨fun z => Θ (sumTuple (u z) (e z)), Θ.continuousOn.comp_continuous (continuous_sumTuple u e) h⟩,
    h, fun _ => rfl⟩

/-- **A map into the image is a pair.** -/
theorem exists_isPairDisc (hs : ∀ y ∈ Θ.source, ∃ (x : SymmetricProductSpace X d) (e : AngleTorus),
    y = sumTuple x e) (h : ∀ z, u' z ∈ Θ.target) : ∃ u e, IsPairDisc Θ u e u' := by
  obtain ⟨G, hG, hGv⟩ := exists_sumTuple_symm (X := X) (d := d)
  have hmem : ∀ z, Θ.symm (u' z) ∈ G.target := fun z => by
    obtain ⟨x, e, hxe⟩ := hs _ (Θ.map_target (h z))
    rw [hxe, ← hGv (x, e)]
    exact G.map_source (hG ▸ mem_univ _)
  have hc : Continuous fun z => G.symm (Θ.symm (u' z)) :=
    G.continuousOn_symm.comp_continuous (Θ.continuousOn_symm.comp_continuous u'.continuous h) hmem
  have hval : ∀ z, sumTuple (G.symm (Θ.symm (u' z))).1 (G.symm (Θ.symm (u' z))).2 =
      Θ.symm (u' z) := fun z => (hGv _).symm.trans (G.right_inv (hmem z))
  refine ⟨⟨_, continuous_fst.comp hc⟩, ⟨_, continuous_snd.comp hc⟩, fun z => ?_, fun z => ?_⟩
  · exact (hval z).symm ▸ Θ.map_target (h z)
  · exact (Θ.right_inv (h z)).symm.trans (congrArg Θ (hval z).symm)

/-- The parts of a pair are determined. -/
theorem IsPairDisc.eq_of_isPairDisc (h : IsPairDisc Θ u e u') (h' : IsPairDisc Θ v f u') :
    u = v ∧ e = f := by
  have key := fun z => sumTuple_inj (Θ.injOn (h.mem_source z) (h'.mem_source z)
    ((h.apply z).symm.trans (h'.apply z)))
  exact ⟨ContinuousMap.ext fun z => (key z).1, ContinuousMap.ext fun z => (key z).2⟩

/-- The value of a pair at a point is the image of a tuple exactly when both parts agree. -/
theorem IsPairDisc.apply_eq_iff (h : IsPairDisc Θ u e u') {x : SymmetricProductSpace X d}
    {p : AngleTorus} (hp : sumTuple x p ∈ Θ.source) (z : closedBall (0 : ℂ) 1) :
    u' z = Θ (sumTuple x p) ↔ u z = x ∧ e z = p := by
  rw [h.apply]
  exact ⟨fun heq => sumTuple_inj (Θ.injOn (h.mem_source z) hp heq), fun h => by rw [h.1, h.2]⟩

section Surface

variable [ChartedSpace ℂ X] [RiemannSurface X] {χ : AngleTorus → ℝ}
  {F : ℂ → ∀ x : SymmetricProductSpace X d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The structures of the family, scaled towards `i` by the cut-off at the points of a map of the
torus. -/
def scaledAlong (χ : AngleTorus → ℝ) (e : C(closedBall (0 : ℂ) 1, AngleTorus))
    (F : ℂ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ℂ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
  fun z x => Scaling.scaleToI (χ (diskExtension e z)) (Scaling.modelMap (F z x))

/-- **The equation of a product**: a pair solves the equation of the products with the torus exactly
when its first part solves that of the scaled structures and the second part is holomorphic. -/
theorem isFamilyDisc_sumTuple_iff
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))}
    (hw : ∀ z, w z = sumTuple (u z) (e z)) :
    IsFamilyDisc (fun z => sumStructure χ (F z)) w ↔ IsFamilyDisc (scaledAlong χ e F) u ∧
      ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z := by
  obtain ⟨hs, hs'⟩ := contMDiffOn_sumOld X
  obtain ⟨hn, hn'⟩ := contMDiffOn_sumNew X
  set f : ℂ → SymmetricProductSpace X d × (X ⊕ AngleTorus) :=
    fun z => (diskExtension u z, Sum.inr (diskExtension e z)) with hf
  have hmem : ∀ z, f z ∈ piece d (sumOld X) (range Sum.inr) := fun z =>
    ⟨fun a _ => mem_sumOld_source a, _, rfl⟩
  have hext : diskExtension w = fun z => gluePoint (sumOld X) (f z) := by
    funext z
    simp only [hf, diskExtension]
    split_ifs <;> exact hw _
  have hchart : ∀ z, f z ∈ (splitChart (sumOld X) (isOpen_range_sumInr X)
      (disjoint_sumOld X)).source := fun z => by rw [splitChart_source]; exact hmem z
  have hprod : ∀ z (a : Fin d → ℂ) (b : ℂ), sumStructure χ (F z) (gluePoint (sumOld X) (f z))
      (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (gluePoint (d := d) (sumOld X)) (f z) ((a, b) : (Fin d → ℂ) × ℂ)) =
      mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (gluePoint (d := d) (sumOld X)) (f z)
        ((scaledAlong χ e F z (diskExtension u z) a, Complex.I * b) : (Fin d → ℂ) × ℂ) :=
    fun z a b => splitPath_apply (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X) hs hs'
      (χ := Sum.elim (fun _ => 0) χ) (J := fun _ => F z) 0 (hchart z) a b
  have hinr : (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z) ↔
      ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => (f z).2) z := by
    refine forall₂_congr fun z _ => ⟨fun h => ?_, fun h => ?_⟩
    · exact ((hn.contMDiffAt ((sumNew X).open_source.mem_nhds
        ((sumNew_spec X).2.1 ▸ mem_univ _))).mdifferentiableAt (by simp)).comp z h
    · have := (hn'.contMDiffAt ((sumNew X).open_target.mem_nhds
        ((sumNew_spec X).2.2 ▸ ⟨_, rfl⟩))).mdifferentiableAt (by simp) |>.comp z h
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun z =>
        ((sumNew X).left_inv ((sumNew_spec X).2.1 ▸ mem_univ _)).symm)
  have hw' : ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) f z → ∀ v : ℂ,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (diskExtension w) z v =
        mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
          (gluePoint (d := d) (sumOld X)) (f z)
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z v,
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (f z).2) z v) : (Fin d → ℂ) × ℂ) := fun z h v => by
    rw [hext]
    exact mfderiv_gluePoint_comp hs hs' h (hmem z) v
  rw [hinr]
  constructor
  · rintro ⟨hsm, heq⟩
    have hsmf : ∀ z ∈ ball (0 : ℂ) 1,
        ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ f z := fun z hz => by
      have hc : ContinuousAt f z :=
        ((MultiplicityUnique.continuousOn_diskExtension u).prodMk
          (continuous_inr.comp_continuousOn
            (MultiplicityUnique.continuousOn_diskExtension e))).continuousAt
          (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
      exact contMDiffAt_of_gluePoint_comp hs hs' (disjoint_sumOld X) hc (hmem z)
        (hext ▸ hsm.contMDiffAt (isOpen_ball.mem_nhds hz))
    have key := fun z hz => (bijective_mfderiv_gluePoint hs hs' (disjoint_sumOld X) (hmem z)).1
      ((hw' z ((hsmf z hz).mdifferentiableAt (by simp)) Complex.I).symm.trans ((heq z hz).trans
        ((congrArg₂ (fun p (v : Fin (d + 1) → ℂ) => sumStructure χ (F z) p v) (congrFun hext z)
          (hw' z ((hsmf z hz).mdifferentiableAt (by simp)) 1)).trans (hprod z _ _))))
    exact ⟨⟨fun z hz => (hsmf z hz).fst.contMDiffWithinAt, fun z hz =>
      congrArg Prod.fst (key z hz)⟩, fun z hz => mdifferentiableAt_complex_of_real
        ((hsmf z hz).snd.mdifferentiableAt (by simp)) (congrArg Prod.snd (key z hz))⟩
  · rintro ⟨⟨hsm, heq⟩, hol⟩
    have hnew := fun z hz => smooth_and_mfderiv_I_of_mdifferentiableAt isOpen_ball hol (z := z) hz
    have hsmf : ∀ z ∈ ball (0 : ℂ) 1,
        ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ f z := fun z hz =>
      (hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).prodMk (hnew z hz).1
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [hext]
      exact ((contMDiffAt_gluePoint hs hs' (hmem z)).comp z (hsmf z hz)).contMDiffWithinAt
    · have hd := hw' z ((hsmf z hz).mdifferentiableAt (by simp))
      refine (hd _).trans (Eq.trans ?_ ((congrArg₂ (fun p (v : Fin (d + 1) → ℂ) =>
        sumStructure χ (F z) p v) (congrFun hext z) (hd 1)).trans (hprod z _ _)).symm)
      congr 1
      exact Prod.ext (heq z hz) (hnew z hz).2

/-- Where the cut-off is one, and where the structures are `i`, scaling changes nothing. -/
theorem scaledAlong_eq {z : ℂ} (h : (∀ x, ∀ v : Fin d → ℂ, F z x v = Complex.I • v) ∨
    χ (diskExtension e z) = 1 ∧ ∀ x, Scaling.modelMap (F z x) * Scaling.modelMap (F z x) = -1 ∧
      IsUnit (Scaling.modelMap (F z x) + Scaling.mulI (Fin d → ℂ)))
    (x : SymmetricProductSpace X d) : scaledAlong χ e F z x = F z x := by
  rcases h with h | ⟨h₁, h₂⟩
  · have hI : Scaling.modelMap (F z x) = Scaling.mulI (Fin d → ℂ) := ContinuousLinearMap.ext (h x)
    exact (congrArg _ hI).trans ((Scaling.scaleToI_mulI _).trans hI.symm)
  · exact (congrArg (Scaling.scaleToI · _) h₁).trans (Scaling.scaleToI_one (h₂ x).1 (h₂ x).2)

/-- **The equation of a pair**: when the map carries the products with the torus to the structures
`F'`, a pair solves the equation of `F'` exactly when its first part solves that of the scaled
structures and the second part is holomorphic. -/
theorem IsPairDisc.isFamilyDisc_iff [ChartedSpace (Fin (d + 1) → ℂ) Y] (h : IsPairDisc Θ u e u')
    (hd : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ Θ.source)
    (hd' : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ.symm Θ.target)
    {F' : ℂ → ∀ y : Y,
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    (hF : ∀ z ∈ ball (0 : ℂ) 1, ∀ y ∈ Θ.source, ∀ v : Fin (d + 1) → ℂ,
      mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y (sumStructure χ (F z) y v) =
        F' z (Θ y) (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y v)) :
    IsFamilyDisc F' u' ↔ IsFamilyDisc (scaledAlong χ e F) u ∧
      ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z :=
  (isFamilyDisc_iff_of_intertwines (u := ⟨_, continuous_sumTuple u e⟩) hd hd' hF h.mem_source
    h.apply).trans (isFamilyDisc_sumTuple_iff fun _ => rfl)

end Surface

end FurtherProofs.NeckTriangles

end
