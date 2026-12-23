/-
Flat connections on products of a torus and a surface.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Quotient
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SurfaceEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.DoubleGauge

/-!
# Flat connections on products of a torus and a surface

A twisted flat connection on the product of a torus and a surface is trivial on each torus, in a
gauge which is unique up to sign.  So a double-valued gauge transformation carries it to the trivial
connection.

## Main definition

* `FurtherProofs.PropertyP.productPoint n hv`: the coordinates of the product.

## Main result

* `FurtherProofs.PropertyP.exists_isTwisted_isDoubleGauge_zero`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {P : Type} [TopologicalSpace P] [ChartedSpace ℂ P]
  {v : Fin 2 → (p : P) → TangentSpace 𝓘(ℝ, ℂ) p} [IsManifold 𝓘(ℝ, ℂ) ∞ P] [T2Space P]
  [SigmaCompactSpace P] (n : Fin 2 → ℤ) (hv : IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ v univ)

/-- The point of the product with a given point of the surface and given coordinates on the torus,
in which the group acts by translations. -/
def productPoint (w : P × EuclideanSpace ℝ (Fin 2)) : torusPiece n hv :=
  (torusRoots P).toPiece finrank_complex_prod
    (isLocalFrameOn_stableFrame hv (isStableFrame_torusTangent n)) (torusLift w.1 w.2)

theorem torusBase_productPoint (w : P × EuclideanSpace ℝ (Fin 2)) :
    torusBase n hv (productPoint n hv w) = Prod.map id FlatTorus.proj w :=
  RootData.base_toPiece _

theorem smul_productPoint (g : Fin 2 → ℤˣ) (p : P) {s s' : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, s' i = s i + if g i = 1 then 0 else 1) :
    g • productPoint n hv (p, s) = productPoint n hv (p, s') :=
  ((torusRoots P).toPiece_smul _ _ g _).symm.trans (congrArg _ (smul_torusLift g p h))

theorem surjective_productPoint : Function.Surjective (productPoint n hv) := fun x => by
  obtain ⟨s, hs⟩ := Manifold.FlatTorus.proj_surjective (torusBase n hv x).2
  obtain ⟨g, hg⟩ : ∃ g : Fin 2 → ℤˣ, g • productPoint n hv ((torusBase n hv x).1, s) = x :=
    RootData.base_eq_iff.1 ((torusBase_productPoint n hv _).trans (Prod.ext rfl hs))
  exact ⟨(_, WithLp.toLp 2 fun i => s i + if g i = 1 then 0 else 1),
    (smul_productPoint n hv g _ fun i => rfl).symm.trans hg⟩

/-- Points in an orbit have coordinates which differ by integers. -/
theorem exists_eq_add_of_smul_productPoint {g : Fin 2 → ℤˣ} {p p' : P}
    {s s' : EuclideanSpace ℝ (Fin 2)}
    (h : productPoint n hv (p', s') = g • productPoint n hv (p, s)) :
    p' = p ∧ ∃ m : Fin 2 → ℤ, s' = s + ∑ k, m k • EuclideanSpace.single k (1 : ℝ) := by
  have h1 : Prod.map id FlatTorus.proj (p', s') = Prod.map id FlatTorus.proj (p, s) := by
    rw [← torusBase_productPoint n hv, ← torusBase_productPoint n hv, h]
    exact RootData.base_smul g _
  refine ⟨congrArg Prod.fst h1, ?_⟩
  choose m hm using Manifold.FlatTorus.proj_eq_proj_iff.1 (congrArg Prod.snd h1)
  refine ⟨fun k => -m k, PiLp.ext fun i => ?_⟩
  have h2 := hm i
  fin_cases i <;> simp [Fin.sum_univ_two] at h2 ⊢ <;> linarith

theorem isLocalDiffeomorph_productPoint :
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) ∞ (productPoint n hv) := fun w => by
  have h1 : Continuous fun w : P × EuclideanSpace ℝ (Fin 2) => torusLift w.1 w.2 :=
    RootData.isClosedEmbedding_val.isInducing.continuous_iff.2
      ((continuous_fst.prodMk (Manifold.FlatTorus.continuous_proj.comp continuous_snd)).prodMk
        (continuous_pi fun i => by fun_prop))
  have h2 : torusBase n hv ∘ productPoint n hv = Prod.map id FlatTorus.proj :=
    funext (torusBase_productPoint n hv)
  refine IsLocalDiffeomorphAt.of_comp_left
    ((RootData.toPiece _ _ _).contMDiff.continuous.comp h1).continuousAt
    (RootData.isLocalDiffeomorph_base _) ?_
  have h3 : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
      (Prod.map id FlatTorus.proj) w :=
    ((Diffeomorph.refl 𝓘(ℝ, ℂ) P ∞).isLocalDiffeomorph w.1).prodMap
      (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ w.2)
  rwa [← h2] at h3

/-- The change of one sign. -/
theorem pairTwist_mulSingle (k : Fin 2) :
    pairTwist (Pi.mulSingle k (-1)) = (![unitI, unitJ] : Fin 2 → ℍ[ℝ]) k := by
  fin_cases k <;> simp [pairTwist]

theorem isUnitPair_pairTwist : IsUnitPair fun k => pairTwist (Pi.mulSingle k (-1)) where
  mul_self k := by
    rw [pairTwist_mulSingle]
    fin_cases k
    exacts [unitI_mul_self, unitJ_mul_self]
  anticommute := by
    rw [pairTwist_mulSingle, pairTwist_mulSingle]
    exact (neg_eq_iff_eq_neg.2 unitJ_mul_unitI).symm

variable {n hv} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → P}
  {l : F → EuclideanSpace ℝ (Fin 2)} {s : Fin 2 → F}

/-- The translations of the torus are symmetries whose twists anticommute. -/
theorem isOddMap_productPoint (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ f) (hl : ContDiff ℝ ∞ l)
    (hs : ∀ k y, f (y + s k) = f y ∧ l (y + s k) = l y + EuclideanSpace.single k 1) :
    IsOddMap (𝓡 4) pairTwist (fun y => productPoint n hv (f y, l y)) s
      fun k => Pi.mulSingle k (-1) where
  contMDiff := (isLocalDiffeomorph_productPoint n hv).contMDiff.comp (hf.prodMk hl.contMDiff)
  apply_add k y := by
    rw [(hs k y).1]
    refine (smul_productPoint n hv _ _ fun i => ?_).symm
    rw [(hs k y).2]
    by_cases h : i = k <;> simp [h]
  anticommute := isUnitPair_pairTwist.anticommute

/-- **A flat connection** is carried to the trivial one by a double-valued gauge transformation,
which is a parallel frame on each torus. -/
theorem exists_isTwisted_isDoubleGauge_zero {A : Fin 4 → torusPiece n hv → ℍ[ℝ]}
    (hA : IsConnection (𝓡 4) pairTwist A)
    (hF : ∀ i j x, curvature (torusPiece n hv).isLocalFrameOn A i j x = 0) :
    ∃ w, IsDoubleGauge (torusPiece n hv).frame pairTwist w A 0 ∧ IsTwisted pairTwist w ∧
      ∀ p, IsFrameAlong (.id ℝ (EuclideanSpace ℝ (Fin 2))) (formPullback
        (torusPiece n hv).isLocalFrameOn (fun s => productPoint n hv (p, s)) A) univ
          fun s => w (productPoint n hv (p, s)) := by
  have ht := (torusPiece n hv).isTwist
  have h1 := fun p : P => isOddMap_productPoint (n := n) (hv := hv) (f := fun _ => p) (l := id)
    (s := fun k => EuclideanSpace.single k 1) contMDiff_const contDiff_id fun k y => ⟨rfl, rfl⟩
  choose u hu hus using fun p => (h1 p).exists_isFrameAlong ht hA hF
  choose r hr using surjective_productPoint n hv
  have h2 : ∀ g p s, u (r (g • productPoint n hv (p, s))).1 (r (g • productPoint n hv (p, s))).2 *
      pairTwist g = pairTwist g * u p s := fun g p s => by
    have h3 := hr (g • productPoint n hv (p, s))
    generalize r (g • productPoint n hv (p, s)) = y at h3 ⊢
    obtain ⟨p', s'⟩ := y
    obtain ⟨rfl, hm⟩ := exists_eq_add_of_smul_productPoint n hv h3
    exact (h1 p').mul_eq_of_apply_add ht (hus p') h3 hm
  have h3 : ∀ p s, u (r (productPoint n hv (p, s))).1 (r (productPoint n hv (p, s))).2 = u p s :=
    fun p s => by simpa [pairTwist] using h2 1 p s
  have h0 : IsTwisted pairTwist fun x => u (r x).1 (r x).2 := fun g x => by
    obtain ⟨⟨p, s⟩, rfl⟩ := surjective_productPoint n hv x
    dsimp only
    rw [h3, eq_mul_inv_iff_mul_eq₀ (ht.ne_zero g), h2]
  refine ⟨fun x => u (r x).1 (r x).2, ⟨fun x => (hu _).norm_eq_one _ (mem_univ _),
    fun g x => .inl (h0 g x), fun x => ?_⟩, h0, fun p => ?_⟩
  rotate_left
  · simp only [h3]
    exact hu p
  obtain ⟨⟨p, s⟩, rfl⟩ := surjective_productPoint n hv x
  obtain ⟨φ, hφ, -, rfl⟩ := exists_ballChart (E := ℂ) p
  have h4 := isOddMap_productPoint (n := n) (hv := hv) (F := ℂ × EuclideanSpace ℝ (Fin 2))
    (f := fun y => φ y.1) (l := Prod.snd) (s := fun k => (0, EuclideanSpace.single k 1))
    (hφ.contMDiff.comp contDiff_fst.contMDiff) contDiff_snd fun k y => by simp
  obtain ⟨a, ha, has⟩ := h4.exists_isFrameAlong ht hA hF
  have h5 : ∀ y : ℂ × EuclideanSpace ℝ (Fin 2), u (φ y.1) y.2 = a y ∨ u (φ y.1) y.2 = -a y := by
    rintro ⟨z, s⟩
    have h5 : ContDiff ℝ ∞ fun s : EuclideanSpace ℝ (Fin 2) => (z, s) :=
      contDiff_const.prodMk contDiff_id
    have h6 := ha.comp isOpen_univ isOpen_univ h5.contDiffOn (mapsTo_univ _ _) fun s _ =>
      formPullback_comp (he := (torusPiece n hv).isLocalFrameOn) (A := A)
        ((h4.contMDiff _).mdifferentiableAt (by simp)) (h5.differentiable (by simp) s)
    refine (h6.eq_or_eq_neg ⟨contDiffOn_formPullback isOpen_univ (h1 (φ z)).contMDiff.contMDiffOn
      fun i => (hA i).1, fun x v _ => re_formPullback (fun i => (hA i).2.1) v⟩ (hu (φ z))
      isUnitPair_pairTwist (fun k s => ?_) (hus (φ z))).imp (fun h => congrFun h s)
      fun h => congrFun h s
    simpa using has k (z, s)
  have h6 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 2)) (𝓡 4) ∞
      (fun y => productPoint n hv (φ y.1, y.2)) (0, s) := by
    have h7 := IsLocalDiffeomorphAt.comp (𝓡 4) _ ((hφ 0).prodMap
      ((Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph s))
      (isLocalDiffeomorph_productPoint n hv (φ 0, s))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h7
    exact h7
  have h7 : h6.localInverse (productPoint n hv (φ 0, s)) = (0, s) :=
    h6.localInverse_left_inv h6.localInverse_mem_target
  have h8 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (a ∘ h6.localInverse) (productPoint n hv (φ 0, s)) :=
    (contDiffOn_univ.1 ha.contDiffOn).contMDiff.contMDiffAt.comp _ h6.localInverse_contMDiffAt
  refine ⟨a ∘ h6.localInverse, h8, ?_, fun i => ?_⟩
  · filter_upwards [h6.localInverse_eventuallyEq_right] with x hx
    have h9 := h5 (h6.localInverse x)
    rw [← h3] at h9
    have h10 : productPoint n hv (φ (h6.localInverse x).1, (h6.localInverse x).2) = x := hx
    rwa [h10] at h9
  · refine (gaugeTransform_eq_zero_of_isFrameAlong (y := (0, s)) ha
      ((h4.contMDiff _).mdifferentiableAt (by simp))
      (h6.mfderivToContinuousLinearEquiv (by simp)).surjective (h8.mdifferentiableAt (by simp))
      ?_ i).symm
    filter_upwards [h6.localInverse_eventuallyEq_left] with y hy
    exact congrArg a hy

/-- A flat connection is carried to the trivial one by a double-valued gauge transformation. -/
theorem exists_isDoubleGauge_zero {A : Fin 4 → torusPiece n hv → ℍ[ℝ]}
    (hA : IsConnection (𝓡 4) pairTwist A)
    (hF : ∀ i j x, curvature (torusPiece n hv).isLocalFrameOn A i j x = 0) :
    ∃ w, IsDoubleGauge (torusPiece n hv).frame pairTwist w A 0 :=
  (exists_isTwisted_isDoubleGauge_zero hA hF).imp fun _ => And.left

end FurtherProofs.PropertyP
