/-
The Riemannian metric of a Kähler structure and its Levi-Civita connection.
-/
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.KahlerKoszul
import Canon.Lemmas.Manifold.LeviCivita
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension

/-!
# The Riemannian metric of a Kähler structure

For a Kähler structure with the form `Ω` and the complex structure `J`, the multiples
`c Ω(X, JY)`, `c > 0`, are Riemannian metrics, and every Kähler connection is the Levi-Civita
connection of each of them.

## Main results

* `FurtherNotions.ExplicitFormula.exists_metric`: the metric.
* `FurtherNotions.ExplicitFormula.leviCivita_eq`: its Levi-Civita connection.
-/

open Bundle Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.ExplicitFormula

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- A field of bilinear forms is smooth if its values on smooth vector fields are. -/
theorem contMDiff_bilinearForm [T2Space M]
    {B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : ∀ X Y : Π x : M, TangentSpace I x, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ fun x => B x (X x) (Y x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ fun x : M =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (B x) := by
  intro x₀
  rw [contMDiffAt_section]
  set t := trivializationAt E (TangentSpace I) x₀ with ht
  set b := finBasis ℝ E with hb
  have hx₀ : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  choose X hX hXt using fun i => FiberBundle.exists_contMDiff_section_eventuallyEq I E
    t.open_baseSet (t.contMDiffOn_localFrame_baseSet ∞ b i) hx₀
  let p : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have hG : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun y => ∑ i, ∑ j, B y (X i y) (X j y) • (p i).smulRight (p j)) x₀ :=
    contMDiffAt_finsetSum fun i _ => contMDiffAt_finsetSum fun j _ =>
      (h _ _ (hX i) (hX j) x₀).smul contMDiffAt_const
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [t.open_baseSet.mem_nhds hx₀, eventually_all.2 hXt] with y hy hXy
  have hy' : y ∈ (chartAt H x₀).source := hy
  have hsymm : ∀ v : E, t.symmL ℝ y v = ∑ i, p i v • X i y := fun v => by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hXy i, t.localFrame_apply_of_mem_baseSet b hy, Trivialization.basisAt,
      Basis.map_apply, t.symmL_apply hy]
    rfl
  ext v w
  have key : B y (t.symmL ℝ y v) (t.symmL ℝ y w) =
      (∑ i, ∑ j, B y (X i y) (X j y) • (p i).smulRight (p j)) v w := by
    rw [hsymm, hsymm]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← key]
  show _ = B y ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y v)
    ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y w)
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hy']

end Smooth

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [T2Space M]
  {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
  (K : Manifold.KahlerStructure (𝓡 m) Ω) {c : ℝ}

/-- **The metric of a Kähler structure.**  The positive multiples of `Ω(·, J·)` are Riemannian
metrics. -/
theorem exists_metric (hc : 0 < c) :
    ∃ γ : ContMDiffRiemannianMetric (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun x : M => TangentSpace (𝓡 m) x), ∀ x X Y, γ.inner x X Y = c * Ω x X (K.J x Y) := by
  let B : Π x : M, EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun x =>
    c • (show EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ from
      Ω x).bilinearComp (ContinuousLinearMap.id ℝ _)
        (show EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) from K.J x)
  have hB : ∀ x X Y, B x X Y = c * Ω x X (K.J x Y) := fun _ _ _ => rfl
  have hpos : ∀ x X, X ≠ 0 → 0 < B x X X := fun x X hX => by
    rw [hB]
    exact mul_pos hc (K.Ω_pos x X hX)
  exact ⟨{
    inner := B
    symm := fun x X Y => congrArg (c * ·) (K.metric_symm x X Y)
    pos := hpos
    isVonNBounded := fun x => isVonNBounded_setOf_posDef_lt_one (B x) (hpos x)
    contMDiff := contMDiff_bilinearForm fun X Y hX hY =>
      contMDiff_const.mul (K.contMDiff_metric hX hY) }, hB⟩

variable {K} {γ : ContMDiffRiemannianMetric (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
  (fun x : M => TangentSpace (𝓡 m) x)}

/-- **The Levi-Civita connection of a Kähler structure** is the Kähler connection. -/
theorem leviCivita_eq (hγ : ∀ x X Y, γ.inner x X Y = c * Ω x X (K.J x Y))
    (D : Manifold.KahlerConnection K) {Y : Π x : M, TangentSpace (𝓡 m) x}
    (hY : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M))
    (x : M) (v : TangentSpace (𝓡 m) x) : Manifold.leviCivita γ Y x v = D.cov Y x v := by
  have hd : ∀ {Z : Π x : M, TangentSpace (𝓡 m) x},
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) →
      MDifferentiableAt (𝓡 m) (𝓡 m).tangent (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) x :=
    fun hZ => hZ.mdifferentiableAt (by simp)
  let S (Z : Π x : M, TangentSpace (𝓡 m) x) (u : TangentSpace (𝓡 m) x) :
    TangentSpace (𝓡 m) x := D.cov Z x u - Manifold.leviCivita γ Z x u
  have htor : ∀ {Z W : Π x : M, TangentSpace (𝓡 m) x},
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 m) M)) →
      S W (Z x) = S Z (W x) := fun {Z W} hZ hW => by
    have h1 := (D.cov.torsion_eq_zero_iff.1 D.torsion_eq_zero) (hd hZ) (hd hW)
    rw [← Manifold.leviCivita_sub_leviCivita γ Z W x, sub_eq_sub_iff_sub_eq_sub] at h1
    exact h1
  have hmet : ∀ {Z W : Π x : M, TangentSpace (𝓡 m) x},
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M)) →
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 m) M)) →
      ∀ u, γ.inner x (S Z u) (W x) = -γ.inner x (S W u) (Z x) := fun {Z W} hZ hW u => by
    have h0 : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ fun y => γ.inner y (Z y) (W y) := by
      simp only [hγ]
      exact contMDiff_const.mul (K.contMDiff_metric hZ hW)
    have h1 := Manifold.mfderiv_inner_eq_leviCivita γ (hd hZ) (hd hW)
      (h0.mdifferentiableAt (by simp)) u
    have h2 := D.cov_metric Z W hZ hW x u
    have h3 : (show ℝ from mfderiv (𝓡 m) 𝓘(ℝ) (fun y => γ.inner y (Z y) (W y)) x u) =
        c * (show ℝ from mfderiv (𝓡 m) 𝓘(ℝ) (fun y => Ω y (Z y) (K.J y (W y))) x u) := by
      have e : (fun y => γ.inner y (Z y) (W y)) = c • fun y => Ω y (Z y) (K.J y (W y)) :=
        funext fun y => hγ y _ _
      have h4 : MDifferentiableAt (𝓡 m) 𝓘(ℝ) (fun y => Ω y (Z y) (K.J y (W y))) x :=
        (K.contMDiff_metric hZ hW).mdifferentiableAt (by simp)
      rw [e, const_smul_mfderiv h4 c]
      rfl
    have h4 : γ.inner x (D.cov Z x u) (W x) + γ.inner x (Z x) (D.cov W x u) =
        γ.inner x (Manifold.leviCivita γ Z x u) (W x) +
          γ.inner x (Z x) (Manifold.leviCivita γ W x u) := by
      rw [← h1, h3, hγ, hγ, ← mul_add]
      exact congrArg (c * ·) h2.symm
    rw [γ.symm x (S W u)]
    simp only [S, map_sub, sub_apply]
    linarith
  choose X hX hXv using fun u : TangentSpace (𝓡 m) x =>
    exists_contMDiff_vectorField_eq (𝓡 m) u
  have hw (w : TangentSpace (𝓡 m) x) : γ.inner x (S Y v) w = 0 := by
    have h1 := hmet hY (hX w) v
    have h2 := htor (hX v) (hX w)
    have h3 := hmet (hX v) hY w
    have h4 := htor hY (hX w)
    have h5 := hmet (hX w) (hX v) (Y x)
    have h6 := htor hY (hX v)
    simp only [hXv] at h1 h2 h3 h4 h5 h6
    rw [h2, h3, ← h4, h5, h6] at h1
    linarith
  by_contra hne
  exact (γ.pos x (S Y v) (sub_ne_zero.2 (Ne.symm hne))).ne' (hw _)

end FurtherNotions.ExplicitFormula
