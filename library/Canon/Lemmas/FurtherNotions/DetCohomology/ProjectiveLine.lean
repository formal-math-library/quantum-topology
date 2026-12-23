import Canon.ClassicalLanglands.ProjectiveLine
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.RationalCurve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.PointTwist
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.FurtherNotions.DetCohomology.SectionFrame

/-!
# The determinant of cohomology on the projective line

On `ℙ¹ × S`, let `N ⊠ O(n)` be the product of the inverse images of a line bundle `N` on `S` and
of the `n`th power of the dual of the ideal of a rational point. Its cohomology is `N` times the
cohomology of `O(n)`, of Euler characteristic `n + 1`, so its determinant is `N^(n+1)`. For
`n = -2` there is only `H¹`, and the determinant is the dual of `N`.

## Main statements

* `FurtherNotions.mk_detCohomology_projectiveLine`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix
open AlgebraicGeometry AlgebraicGeometry.DetCohomology _root_.DetCohomology
open AlgebraicGeometry.Scheme.Modules (IsGenerator)

namespace FurtherNotions

open ClassicalLanglands.CurveBridge in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Over the point the function one on the projective line resolves the structure sheaf. -/
theorem isQuasiIso_oneFrame_projectiveLine (k : Type u) [Field k] [IsAlgClosed k] :
    (oneFrame (projectiveLine k).hom ⊤).IsQuasiIso := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  have := ClassicalLanglands.CurveBridge.isIntegral (projectiveLine k).hom
  let D : ProjectiveChartData (projectiveLine k).hom := projectiveSpaceChartData 1 k
  have hr : (projectiveLine.chart k 0).opensRange = D.chart (0 : Fin 2) := by
    change (Spec.map (projectiveLine.chartEquiv k 0).symm.toCommRingCatIso.hom ≫
      Proj.awayι (grading 1 k) (MvPolynomial.X 0) (coordinate_mem 1 k 0) one_pos).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
    rfl
  obtain ⟨z⟩ : Nonempty (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))) := inferInstance
  have : Nonempty (D.chart (0 : Fin 2)) :=
    ⟨⟨projectiveLine.chart k 0 z, hr ▸ ⟨z, rfl⟩⟩⟩
  refine isQuasiIso_oneFrame_top _ (bijective_appTop_of_universallyClosed _)
    ⟨_, D.isAffineOpen_chart (0 : Fin 2)⟩ ⟨_, D.isAffineOpen_chart (1 : Fin 2)⟩ ?_
    (t := D.ratio (0 : Fin 2) (1 : Fin 2)) (s := D.ratio (1 : Fin 2) (0 : Fin 2)) ?_
    (D.basicOpen_ratio _ _) ?_
  · refine le_antisymm le_top (D.iSup_chart.ge.trans (iSup_le fun j => ?_))
    change Fin 2 at j
    fin_cases j
    exacts [le_sup_left, le_sup_right]
  · exact (D.ratio_mul (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)).trans
      ((congrArg _ (D.ratio_self (0 : Fin 2))).trans (map_one _))
  · refine eq_top_iff.2 ((D.closure_eq_top (0 : Fin 2)).ge.trans (Subring.closure_le.2 ?_))
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
    · exact Subring.subset_closure (.inl ⟨c, rfl⟩)
    · change Fin 2 at j
      fin_cases j
      · exact D.ratio_self (0 : Fin 2) ▸ one_mem _
      · exact Subring.subset_closure (.inr rfl)

/-- On the projective line a generator over the preimage of an affine open of the base resolves the
cohomology of its module. -/
theorem isQuasiIso_lineFrame_projectiveLine {k : Type u} [Field k] [IsAlgClosed k]
    {S : Over (Spec (.of k))} {M : (Total (projectiveLine k).hom S).Modules} {W : S.left.Opens}
    (hW : IsAffineOpen W) {g : Γ(M, pullback.snd (projectiveLine k).hom S.hom ⁻¹ᵁ W)}
    (hg : IsGenerator M g) : (lineFrame g).IsQuasiIso := by
  have := projectiveLine.isSmoothProjectiveCurve_hom k
  let O := Scheme.Modules.structureModule (Total (projectiveLine k).hom (specBase k))
  have hone : ∀ {W W' : (specBase k).left.Opens} (h : W' ≤ W),
      (oneFrame (projectiveLine k).hom W).restrict h = oneFrame (projectiveLine k).hom W' :=
    fun h => Frame.ext rfl rfl (heq_of_eq (funext fun j => j.elim0))
      (heq_of_eq (funext₂ fun i U =>
        map_one ((Total _ (specBase k)).presheaf.map (homOfLE _).op).hom))
      (heq_of_eq (funext fun j => j.elim0))
  let a : Resolution O (⟨⊤, isAffineOpen_top (Spec (.of k))⟩ : (specBase k).left.affineOpens) :=
    ⟨oneFrame (projectiveLine k).hom ⊤, fun W h => by
      rcases PointCurve.point_opens (k := k) W.1 with hW | hW
      · exact isQuasiIso_bot hW _
      · rw [hone, hW]
        exact isQuasiIso_oneFrame_projectiveLine k⟩
  have hO : ∀ A : (Total (projectiveLine k).hom (specBase k)).Opens,
      IsGenerator O (U := A) (1 : Γ(Total (projectiveLine k).hom (specBase k), A)) :=
    Scheme.Modules.isGenerator_one
  have hOV : O.IsVectorBundle := (Scheme.Modules.isInvertible_of_isGenerator fun _ =>
    ⟨⊤, trivial, _, hO ⊤⟩).isVectorBundle
  let φ : S ⟶ specBase k := Over.homMk S.hom
  have h1 : a.toFrame = lineFrame (M := O) (W := ⊤)
      (1 : Γ(Total (projectiveLine k).hom (specBase k), _)) :=
    Frame.ext rfl rfl (heq_of_eq (Matrix.ext fun j => j.elim0)) (heq_of_eq (funext₂ fun i U =>
      (map_one ((Total _ (specBase k)).presheaf.map
        (homOfLE (box_le_preimage U.1 ⊤)).op).hom).symm)) (heq_of_eq (funext fun j => j.elim0))
  have h : (a.toFrame.pullback φ (V' := W) le_top).IsQuasiIso :=
    isQuasiIso_pullback_curve hOV φ _ a ⟨W, hW⟩ le_top
  exact isQuasiIso_lineFrame_of_isGenerator
    ((hO _).pullbackSection_of_le (totalMap (projectiveLine k).hom φ) hOV.isQuasicoherent _) hg
    ((congrArg Frame.IsQuasiIso ((congrArg (Frame.pullback φ _) h1).trans
      (lineFrame_pullback φ _ _))).mp h)

section ProjectiveLine

open Scheme (LineClass)

variable {k : Type u} [Field k] [IsAlgClosed k] {S : Over (Spec (.of k))}

/-- On the projective line the determinant of cohomology of the inverse image of a line bundle of
the base is that line bundle. -/
theorem nonempty_detCohomology_pullback_projectiveLine {N : S.left.Modules} (hN : N.IsInvertible) :
    Nonempty (detCohomology (projectiveLine k).hom S
      ((Scheme.Modules.pullback (pullback.snd _ S.hom)).obj N) ≅ N) :=
  nonempty_detCohomology_pullback_iso hN fun V _ he =>
    isQuasiIso_lineFrame_projectiveLine V.2 (he.pullbackSection _ hN.isVectorBundle.isQuasicoherent)

/-- On the projective line the determinant of cohomology of `N ⊠ O(-n)` is `N^(1-n)`. -/
theorem mk_detCohomology_projectiveLine {y : Spec (.of k) ⟶ (projectiveLine k).left}
    (hy : y ≫ (projectiveLine k).hom = 𝟙 _) (c : S.left.LineClass) (n : ℤ)
    [IsSmoothProjectiveCurve (projectiveLine k).hom]
    {M : (Total (projectiveLine k).hom S).Modules} (hM : M.IsInvertible)
    (h : LineClass.mk M hM = LineClass.pullback (pullback.snd (projectiveLine k).hom S.hom) c *
      LineClass.pullback (pullback.fst (projectiveLine k).hom S.hom)
        (LineClass.mk _ (isInvertible_idealModule_point hy)) ^ n) :
    LineClass.mk (detCohomology (projectiveLine k).hom S M)
      (isInvertible_detCohomology_curve hM.isVectorBundle) = c ^ (1 - n) := by
  let ι := LineClass.pullback (pullback.fst (projectiveLine k).hom S.hom)
    (LineClass.mk _ (isInvertible_idealModule_point hy))
  let p := LineClass.pullback (pullback.snd (projectiveLine k).hom S.hom)
  let σ := LineClass.pullback (pointSection hy S)
  have hσp : σ (p c) = c := by
    refine (LineClass.pullback_pullback _ _ c).trans ?_
    rw [pointSection_snd]
    exact LineClass.pullback_id c
  have hσι : σ ι = 1 := by
    refine (LineClass.pullback_pullback _ _ _).trans ?_
    rw [pointSection_fst, ← LineClass.pullback_pullback, LineClass.eq_one_of_subsingleton
      (LineClass.pullback y _), map_one]
  have key : ∀ {M M' : (Total (projectiveLine k).hom S).Modules} (hM : M.IsInvertible)
      (hM' : M'.IsInvertible), LineClass.mk M' hM' = LineClass.mk M hM * ι →
      LineClass.mk (detCohomology (projectiveLine k).hom S M)
        (isInvertible_detCohomology_curve hM.isVectorBundle) =
      LineClass.mk (detCohomology (projectiveLine k).hom S M')
        (isInvertible_detCohomology_curve hM'.isVectorBundle) * σ (LineClass.mk M hM) := by
    intro M M' hM hM' h
    obtain ⟨e⟩ := nonempty_detCohomology_twist_point hy hM
    obtain ⟨e'⟩ := LineClass.mk_eq_mk_iff.1 h
    exact LineClass.mk_eq_mk_iff.2
      ⟨e ≪≫ Scheme.Modules.tensorMapIso (detCohomologyIso e').symm (Iso.refl _)⟩
  induction n generalizing M with
  | zero =>
    obtain ⟨N, hN, rfl⟩ := LineClass.mk_surjective c
    obtain ⟨e⟩ := LineClass.mk_eq_mk_iff.1 (h.trans (mul_one _))
    obtain ⟨e'⟩ := nonempty_detCohomology_pullback_projectiveLine hN
    exact (LineClass.mk_eq_mk_iff.2 ⟨detCohomologyIso e ≪≫ e'⟩).trans (zpow_one _).symm
  | succ n ih =>
    obtain ⟨M', hM', h'⟩ := LineClass.mk_surjective (p c * ι ^ (n : ℤ))
    have h1 := key hM' hM (by rw [h, h', zpow_add_one, mul_assoc])
    rw [ih hM' h', h', map_mul, map_zpow, hσι, hσp, one_zpow, mul_one] at h1
    refine (eq_mul_inv_iff_mul_eq.2 h1.symm).trans ((zpow_sub_one c _).symm.trans ?_)
    congr 1
    ring
  | pred n ih =>
    obtain ⟨M', hM', h'⟩ := LineClass.mk_surjective (p c * ι ^ (-n : ℤ))
    rw [key hM hM' (by rw [h, h', mul_assoc, ← zpow_add_one, sub_add_cancel]), ih hM' h', h,
      map_mul, map_zpow]
    change _ * (σ (p c) * σ ι ^ _) = _
    rw [hσι, hσp, one_zpow, mul_one, ← zpow_add_one]
    congr 1
    ring

/-- For a module `V` on `ℙ¹ × S` that is the inverse image of a line bundle `N` of the base, the
determinant of cohomology of `V` twisted by `O(-n)` is `N^(1-n)`. -/
theorem mk_detCohomology_tensor_projectiveLine {y : Spec (.of k) ⟶ (projectiveLine k).left}
    (hy : y ≫ (projectiveLine k).hom = 𝟙 _) [IsSmoothProjectiveCurve (projectiveLine k).hom]
    {L : (projectiveLine k).left.Modules} (hL : L.IsInvertible) {n : ℤ}
    (h : LineClass.mk L hL = LineClass.mk _ (isInvertible_idealModule_point hy) ^ n)
    {N : S.left.Modules} (hN : N.IsInvertible) {V : (Total (projectiveLine k).hom S).Modules}
    (e : V ≅ (Scheme.Modules.pullback (pullback.snd (projectiveLine k).hom S.hom)).obj N) :
    ∃ hD, LineClass.mk (detCohomology (projectiveLine k).hom S (Scheme.Modules.tensorObj V
      ((Scheme.Modules.pullback (pullback.fst (projectiveLine k).hom S.hom)).obj L))) hD =
        LineClass.mk N hN ^ (1 - n) := by
  let M := Scheme.Modules.tensorObj
    ((Scheme.Modules.pullback (pullback.snd (projectiveLine k).hom S.hom)).obj N)
    ((Scheme.Modules.pullback (pullback.fst (projectiveLine k).hom S.hom)).obj L)
  have hM : M.IsInvertible := (hN.pullback _).tensorObj (hL.pullback _)
  let i := detCohomologyIso (f := (projectiveLine k).hom) (S := S)
    (Scheme.Modules.tensorMapIso e (Iso.refl
      ((Scheme.Modules.pullback (pullback.fst (projectiveLine k).hom S.hom)).obj L)))
  exact ⟨(isInvertible_detCohomology_curve hM.isVectorBundle).of_iso i.symm,
    (LineClass.mk_eq_mk_iff.2 ⟨i⟩).trans (mk_detCohomology_projectiveLine hy (LineClass.mk N hN) n
      hM (by
        rw [← map_zpow, ← h]
        rfl))⟩

end ProjectiveLine

end FurtherNotions
