/-
Copies of closed slices and bordisms as parts of four-manifolds with a Hopf map.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphPullback
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Lined
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfParts
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.TorusLine

/-!
# Copies of slices and bordisms with a map to the two-torus

A map to the two-torus is a Hopf map without zeros.  Closed slices and bordisms over manifolds with
such a map are parts of four-manifolds with a Hopf map.

## Main definition

* `FurtherProofs.Orbifold.torusMark A f`: the isomorphisms of the fibres.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.isHopf_of_torusLine`: slices.
* `FurtherProofs.Orbifold.Bordism.isHopfPart_of_isLined`: bordisms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Copy

universe u

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {n : ℕ} {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame I M n} {F : QuaternionBundle T}
  {G : InstantonKnot.QuaternionBundle S} {e : M ≃ₜ X} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

section

variable [ChartedSpace H X] [IsManifold I ∞ X] {f : M → Circle × Circle}
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I X}

/-- The bundle of a map to the two-torus over a copy of an oriented manifold. -/
private theorem isHopfOver_of_torusLine (hX : (regular : Set (Cover I X)) = univ)
    (hF : F.IsWindow G.toMetricBundle e) (he : ContMDiff I I ∞ e) (he' : ContMDiff I I ∞ e.symm)
    (hf : ContMDiff I ((𝓡 1).prod (𝓡 1)) ∞ f) (hG : G.IsLineBy (fun x => torusLine (f x)) U)
    (hS : S.IsOriented o) (ho : o'.Preserves o e.symm) :
    F.IsHopfOver o' (fun x => ((f (e.symm x)).1, (f (e.symm x)).2))
      fun x => (torusTurn (f (e.symm x))).trans (U (e.symm x)) := by
  have hf1 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ((f (e.symm x)).1 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp (hf.comp he'))
  have hf2 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ((f (e.symm x)).2 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp (hf.comp he'))
  -- the projection is a local diffeomorphism
  have key (y : Cover I X) : ∃ j : OpenPartialHomeomorph M (Cover I X), y ∈ j.target ∧
      (∀ z ∈ j.target, e.symm (proj z) = j.symm z) ∧ G.IsIdentification F.cover j := by
    obtain ⟨j, hx, hxy, hj, hG'⟩ := hF.exists_sheet (e.apply_symm_apply (proj y)).symm
    refine ⟨j, hxy ▸ j.map_source hx, fun z hz => ?_, hG'⟩
    have h1 := hj _ (j.map_target hz)
    rw [j.right_inv hz] at h1
    rw [h1, e.symm_apply_apply]
  have hp : ContMDiff I I ∞ (proj : Cover I X → X) := fun y => by
    obtain ⟨j, hy, hj, hG'⟩ := key y
    refine (he.contMDiffAt.comp y (hG'.contMDiffOn_symm.contMDiffAt
      (j.open_target.mem_nhds hy))).congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds hy] with z hz
    exact e.symm_apply_eq.1 (hj z hz)
  have hd (y : Cover I X) : ∃ j : OpenPartialHomeomorph M (Cover I X), y ∈ j.target ∧
      G.IsIdentification F.cover j ∧ j.symm y = e.symm (proj y) ∧ ∀ v : E,
        mfderiv I I e.symm (proj y) (mfderiv I I proj y v) = mfderiv I I j.symm y v := by
    obtain ⟨j, hy, hj, hG'⟩ := key y
    refine ⟨j, hy, hG', (hj y hy).symm, fun v => ?_⟩
    have h1 := mfderiv_comp y (he'.mdifferentiable (by simp) (proj y))
      (hp.mdifferentiable (by simp) y)
    have h2 : e.symm ∘ proj =ᶠ[𝓝 y] j.symm := by
      filter_upwards [j.open_target.mem_nhds hy] with z hz using hj z hz
    exact congrArg (fun L : E →L[ℝ] E => L v) (h1.symm.trans h2.mfderiv_eq)
  refine ⟨QuaternionBundle.isHopfBy_of_torusLine hf hF hG,
    ⟨hf1.prodMk_space hf2, fun x hx => Circle.coe_ne_zero _ (congrArg Prod.fst hx),
      fun hx => absurd hx (Circle.coe_ne_zero _), fun hx => absurd hx (Circle.coe_ne_zero _)⟩,
    ⟨hp, fun {y} => iff_of_true (hX ▸ mem_univ y) ⟨Circle.coe_ne_zero _, Circle.coe_ne_zero _⟩,
      fun y => ?_⟩, ?_⟩
  · obtain ⟨ρ, hρ⟩ := exists_squareRoot (Circle.coe_ne_zero (f (e.symm (proj y))).1)
    obtain ⟨τ, hτ⟩ := exists_squareRoot (Circle.coe_ne_zero (f (e.symm (proj y))).2)
    obtain ⟨W, hW, hWo, hyW⟩ := mem_nhds_iff.1
      (((hf1.comp hp).continuous.continuousAt.eventually hρ).and
        ((hf2.comp hp).continuous.continuousAt.eventually hτ))
    have hr : ContMDiffOn I 𝓘(ℝ, ℂ × ℂ) ∞
        (fun z => (ρ (f (e.symm (proj z))).1, τ (f (e.symm (proj z))).2)) W := fun z hz =>
      (((hW hz).1.1.comp_contMDiffAt ((hf1.comp hp) z)).prodMk_space
        ((hW hz).2.1.comp_contMDiffAt ((hf2.comp hp) z))).contMDiffWithinAt
    refine ⟨W, _, hyW, ⟨hWo, hr, fun hz => Prod.ext (hW hz).1.2 (hW hz).2.2⟩,
      fun z hz v w hvw => ?_⟩
    have h1 := mfderiv_prodMk (hp.mdifferentiable (by simp) z)
      ((hr.contMDiffAt (hWo.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [h1] at hvw
    obtain ⟨j, hz', hG', -, hj⟩ := hd z
    have h2 := (hj v).symm.trans ((congrArg (mfderiv I I e.symm (proj z))
      (congrArg Prod.fst hvw)).trans (hj w))
    rw [← hG'.symm.mfderiv_symm_mfderiv hz' v, ← hG'.symm.mfderiv_symm_mfderiv hz' w]
    exact congrArg _ h2
  · obtain ⟨hn, h1⟩ := hS
    refine ⟨hn, fun y _ => ?_⟩
    obtain ⟨j, hy, hG', hjy, hj⟩ := hd y
    refine (Manifold.frameSign_mfderiv_of_preservesAt (ho (proj y)) rfl _).symm.trans
      (Eq.trans ?_ (h1 (e.symm (proj y))))
    refine congrArg (Manifold.frameSign _) (funext fun i => (hj _).trans ?_)
    exact (hG'.symm.mfderiv_frame _ y hy).trans
      (congrArg (fun z => (S.frame (Fin.cast hn i) z : E)) hjy)

end

/-- **The bundle of a map to the two-torus** over a copy of an open part of an oriented manifold. -/
theorem QuaternionBundle.exists_isHopfOver (hX : (regular : Set (Cover I X)) = univ)
    (hF : F.IsWindow G.toMetricBundle e) {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H M₀]
    [IsManifold I ∞ M₀] {S₀ : InstantonKnot.MetricFrame I M₀ n} {o₀ : Manifold.Orientation I M₀}
    (hS₀ : S₀.IsOriented o₀) {f : M₀ → Circle × Circle} (hf : ContMDiff I ((𝓡 1).prod (𝓡 1)) ∞ f)
    {a : OpenPartialHomeomorph M M₀} (has : a.source = univ) (ha : S.IsPositive S₀ a)
    (hG : G.IsLineBy (fun x => torusLine (f (a x))) U) :
    ∃ (_ : ChartedSpace H X) (_ : IsManifold I ∞ X) (o : Manifold.Orientation I X)
      (j : OpenPartialHomeomorph X M₀), (∀ x, j x = a (e.symm x)) ∧ j.source = univ ∧
        j.target = a.target ∧ ContMDiffOn I I ∞ j j.source ∧ ContMDiffOn I I ∞ j.symm j.target ∧
        o.Preserves o₀ j ∧ F.IsHopfOver o (fun x => ((f (j x)).1, (f (j x)).2))
          fun x => (torusTurn (f (j x))).trans (U (e.symm x)) := by
  have hx (x : M) : x ∈ a.source := has ▸ mem_univ x
  have hal : IsLocalDiffeomorph I I ∞ a := fun x => ⟨⟨a.toPartialEquiv, a.open_source,
    a.open_target, ha.contMDiffOn, ha.contMDiffOn_symm⟩, hx x, fun _ _ => rfl⟩
  obtain ⟨o₁, ho₁⟩ := (Manifold.Orientation.existsUnique_preserves o₀
    (hal.contMDiff.of_le (by simp)) fun x => (hal x).bijective_mfderiv (by simp)).exists
  -- the frames are positive
  have hS : S.IsOriented o₁ := by
    obtain ⟨rfl, h1⟩ := hS₀
    refine ⟨rfl, fun x => ?_⟩
    obtain ⟨B, hB, hB'⟩ := ha.exists_matrix x (hx x)
    refine (Manifold.frameSign_mfderiv_of_preservesAt (ho₁ x) rfl _).symm.trans
      (Eq.trans ?_ (InstantonKnot.frameSign_sum_smul (h1 (a x)) hB))
    exact congrArg _ (funext fun i => hB' i)
  obtain ⟨_, _, o, Φ, hΦ, ho⟩ := e.symm.exists_orientation_pullback o₁
  have h1 : ⇑Φ = e.symm := funext hΦ
  have h2 : ⇑Φ.symm = e := funext fun y => Φ.injective (by simp [h1])
  have h3 := Φ.contMDiff
  have h4 := Φ.symm.contMDiff
  rw [h1] at ho h3
  rw [h2] at h4
  refine ⟨inferInstance, inferInstance, o, e.symm.toOpenPartialHomeomorph.trans a, fun x => rfl,
    eq_univ_of_forall fun x => ⟨mem_univ _, hx _⟩, by simp,
    (hal.contMDiff.comp h3).contMDiffOn, (h4.contMDiffOn (s := univ)).comp' ha.contMDiffOn_symm,
    fun x => ?_, isHopfOver_of_torusLine hX hF h4 h3 (hf.comp hal.contMDiff) hG hS ho⟩
  exact Manifold.Orientation.PreservesAt.comp (f := e.symm) (g := a) (ho₁ _) (ho x)
    (hal.contMDiff.mdifferentiable (by simp) _) (h3.mdifferentiable (by simp) _)

end Copy

/-- The isomorphisms of the fibres of a closed slice `A` with the bundle of a map to the torus. -/
def torusMark (A : InstantonKnot.FloerSlice) (f : A.Space → Circle × Circle) (y : A.Space) :
    ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  (torusTurn (f y)).trans (A.turn (fun z => torusLine (f z)) y)

/-- A copy of a closed slice whose bundle is that of a map to the torus. -/
theorem FloerSlice.isHopf_of_torusLine {A : InstantonKnot.FloerSlice} {N : FloerSlice}
    {φ : A.Space ≃ₜ N.Space} (hφ : N.bundle.IsWindow A.bundle.toMetricBundle φ)
    (hN : (regular : Set (Cover (𝓡 3) N.Space)) = univ) {f : A.Space → Circle × Circle}
    (hf : ContMDiff (𝓡 3) ((𝓡 1).prod (𝓡 1)) ∞ f)
    (hA : A.bundle.IsOfLine fun y => torusLine (f y)) :
    N.IsHopf A.marked.orientation (fun y => (↑(f y).1, ↑(f y).2)) φ.symm
      fun y => torusMark A f (φ.symm y) := by
  obtain ⟨_, _, o, j, hj, hjs, -, h1, h2, ho, h⟩ := QuaternionBundle.exists_isHopfOver hN hφ
    A.isOriented hf (a := .refl _) rfl
    (InstantonKnot.MetricFrame.isIdentification_refl_iff.2 rfl).isPositive
    (InstantonKnot.FloerSlice.isLineBy_turn hA)
  obtain h3 : ⇑j = φ.symm := funext hj
  rw [h3] at ho h
  exact ⟨_, _, o, fun x => ⟨⟨j.toPartialEquiv, j.open_source, j.open_target, h1, h2⟩,
    hjs ▸ mem_univ x, fun y _ => (hj y).symm⟩, ho, h⟩

/-- **A copy of a closed bordism** which is a part of a four-manifold with a map to the torus is a
part of each four-manifold with a Hopf map which contains this part. -/
theorem Bordism.isHopfPart_of_isLined {ι κ : Type} {A : ι → InstantonKnot.FloerSlice}
    {A' : κ → InstantonKnot.FloerSlice} {X₀ : InstantonKnot.Bordism A A'} {N : ι → FloerSlice}
    {N' : κ → FloerSlice} {X : Bordism N N'} {φ : ∀ i, (A i).Space ≃ₜ (N i).Space}
    {φ' : ∀ k, (A' k).Space ≃ₜ (N' k).Space} {Φ : X₀.Space ≃ₜ X.Space}
    (hΦ : X.bundle.IsWindow X₀.bundle.toMetricBundle Φ)
    (hX : (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space)) = univ)
    (hin : ∀ i p, p.1 < 0 → X.incoming i (p.1, φ i p.2) = Φ (X₀.incoming i p))
    (hout : ∀ k p, 0 < p.1 → X.outgoing k (p.1, φ' k p.2) = Φ (X₀.outgoing k p)) {M₀ : Type}
    [TopologicalSpace M₀] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M₀]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M₀]
    {T₀ : InstantonKnot.MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₀ 4}
    {o₀ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M₀} (hT₀ : T₀.IsOriented o₀)
    {f : M₀ → Circle × Circle} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 1).prod (𝓡 1)) ∞ f)
    {V : Set M₀} {e : ∀ i, ℝ × (A i).Space → M₀} {e' : ∀ k, ℝ × (A' k).Space → M₀} {a R}
    (h : X₀.IsLined T₀ (fun x => torusLine (f x)) V e e' a R)
    {l : ∀ i, (A i).Space → Circle × Circle} (hl : ∀ i p, p.1 < -1 → f (e i p) = l i p.2)
    {l' : ∀ k, (A' k).Space → Circle × Circle} (hl' : ∀ k p, 1 < p.1 → f (e' k p) = l' k p.2)
    {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T}
    {o : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M} {ψ : M → ℂ × ℂ} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hF : F.IsHopfOver o ψ U) {b : OpenPartialHomeomorph M₀ M}
    (hb : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ b b.source)
    (hb' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ b.symm b.target)
    (ho : ∀ x ∈ b.source, o₀.PreservesAt o b x) (hV : V ⊆ b.source)
    (hψ : ∀ x ∈ V, ψ (b x) = (↑(f x).1, ↑(f x).2)) :
    X.IsHopfPart F U (b '' V) (fun i p => b (e i (p.1, (φ i).symm p.2)))
      (fun k p => b (e' k (p.1, (φ' k).symm p.2))) (fun i y => torusMark (A i) (l i) ((φ i).symm y))
      fun k y => torusMark (A' k) (l' k) ((φ' k).symm y) := by
  obtain ⟨_, _, o', j, hj, hjs, hjt, h1, h2, ho', hX'⟩ := QuaternionBundle.exists_isHopfOver hX hΦ
    hT₀ hf h.source_eq h.isPositive h.isLineBy
  have hju (x : X.Space) : x ∈ j.source := hjs ▸ mem_univ x
  have hjV (x : X.Space) : j x ∈ V := h.target_eq ▸ hjt ▸ j.map_source (hju x)
  have hψ' (x : X.Space) := hψ (j x) (hjV x)
  have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (j.trans b)
    (j.trans b).source := hb.comp' h1
  have h4 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (j.trans b).symm
    (j.trans b).target := h2.comp' hb'
  have hji (i) (p : ℝ × (N i).Space) (hp : p.1 < -1) :
      Φ.symm (X.incoming i p) = X₀.incoming i (p.1, (φ i).symm p.2) := by
    rw [Φ.symm_apply_eq, ← hin i _ (by linarith), (φ i).apply_symm_apply]
    rfl
  have hjk (k) (p : ℝ × (N' k).Space) (hp : 1 < p.1) :
      Φ.symm (X.outgoing k p) = X₀.outgoing k (p.1, (φ' k).symm p.2) := by
    rw [Φ.symm_apply_eq, ← hout k _ (by linarith), (φ' k).apply_symm_apply]
    rfl
  have hai (i) (p : ℝ × (N i).Space) (hp : p.1 < -1) :
      j (X.incoming i p) = e i (p.1, (φ i).symm p.2) := by rw [hj, hji i p hp, h.incoming i _ hp]
  have hak (k) (p : ℝ × (N' k).Space) (hp : 1 < p.1) :
      j (X.outgoing k p) = e' k (p.1, (φ' k).symm p.2) := by rw [hj, hjk k p hp, h.outgoing k _ hp]
  refine ⟨j.trans b, _, eq_univ_of_forall fun x => ⟨hju x, hV (hjV x)⟩, ?_,
    hX'.isOver.isPositive hF.isHopfMap hF.isHopfSpace hX'.isHopfSpace hF.isOver h3 h4
      (fun x _ => hψ' x) fun x hx => ?_, fun x p q => ?_,
    hX'.isCovered hF.isHopfMap hF.isHopfSpace hX'.isHopfSpace hF.toIsHopfBy h3 h4 fun x _ => hψ' x,
    fun i p hp => congrArg b (hai i p hp), fun k p hp => congrArg b (hak k p hp),
    fun i z _ hz => ?_, fun k z _ hz => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target'', hjt, h.target_eq, inter_eq_right.2 hV]
  · exact Manifold.Orientation.PreservesAt.comp (f := j) (g := b) (ho _ hx.2) (ho' x)
      ((hb.contMDiffAt (b.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
      ((h1.contMDiffAt (j.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))
  · have h5 := hX'.map_mul x
    set u := (torusTurn (f (j x))).trans (R (Φ.symm x))
    obtain ⟨p, rfl⟩ := u.surjective p
    obtain ⟨q, rfl⟩ := u.surjective q
    simp only [← h5, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      hF.map_mul]
  · refine congrArg₂ (fun (u : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) x => u.symm.trans (U (b x))) ?_ (hai i _ hz)
    rw [hai i _ hz, hji i _ hz, hl i (_, _) hz, h.turn_incoming i (_, _) hz]
    exact congrArg (fun L => (torusTurn _).trans ((A i).turn L _))
      (funext fun y => congrArg torusLine (hl i (_, y) hz))
  · refine congrArg₂ (fun (u : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) x => u.symm.trans (U (b x))) ?_ (hak k _ hz)
    rw [hak k _ hz, hjk k _ hz, hl' k (_, _) hz, h.turn_outgoing k (_, _) hz]
    exact congrArg (fun L => (torusTurn _).trans ((A' k).turn L _))
      (funext fun y => congrArg torusLine (hl' k (_, y) hz))

end FurtherProofs.Orbifold
