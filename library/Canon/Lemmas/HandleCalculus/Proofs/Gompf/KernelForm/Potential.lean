/-
Systems of rank one without holonomy.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.CarriedSystem
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.CircleEdge
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Systems of rank one without holonomy

Let a space be covered by a vector space.  A twist which has unit one on the closed curves that
generate the deck transformations is trivial, up to units at the points.  This is applied to the
tube of a circle in a surface, off the surface.

## Main results

* `Canon.EdgeTwist.exists_eq_gauge`: twists of a space that is covered by a vector space.
* `HandleCalculus.Gompf.exists_eq_gauge_turnPart`: twists of the tube off the surface.
* `HandleCalculus.Gompf.exists_potential`: twists of a space near such a tube.
-/

open Function Set Topology Canon Canon.EdgeTwist HandleCalculus.Wall

noncomputable section

namespace Canon.EdgeTwist

variable {X E : Type} [TopologicalSpace X] {R : Type} [CommRing R] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **A twist without holonomy** is trivial up to units at the points.  Here the space has a
covering `P` by a vector space, and the set `S` generates its deck transformations. -/
theorem exists_eq_gauge (θ : EdgeTwist X R) (P : C(E, X))
    (hP : ∀ σ : SingularSimplex X 1, ∃ τ : SingularSimplex E 1, P.comp τ = σ) {S : Set E}
    (hS : ∀ z z', P z = P z' → z' - z ∈ AddSubgroup.closure S)
    (hS' : ∀ s ∈ S, ∀ z, P (z + s) = P z)
    (h : ∀ s ∈ S, ∀ γ : SingularSimplex X 1, (∀ t, γ t = P (t 1 • s)) → θ.val γ = 1) :
    ∃ w : X → Rˣ, θ = (EdgeTwist.trivial X R).gauge w := by
  let L : C(unitInterval × E, E) := ⟨fun q => (q.1 : ℝ) • q.2, by fun_prop⟩
  let w : E → Rˣ := fun z => θ.val (P.comp (trackSimplex L z))
  -- the twist of the vector space
  have h1 : ∀ τ : SingularSimplex E 1,
      θ.val (P.comp τ) = (w (τ (simplexVertex 0)))⁻¹ * w (τ (simplexVertex 1)) := fun τ => by
    have h2 := (θ.comap P).val_mul_track L τ
    have h3 : (L.curry 0).comp τ = ContinuousMap.const _ 0 := ContinuousMap.ext fun t => by
      simp [L]
    have h4 : (L.curry 1).comp τ = τ := ContinuousMap.ext fun t => by simp [L]
    rw [h3, h4, val_const, one_mul] at h2
    rw [eq_inv_mul_iff_mul_eq]
    exact h2.symm
  -- it is invariant under the deck transformations
  have h2 : ∀ s ∈ S, ∀ z, w (z + s) = w z := fun s hs z => by
    let J : C(unitInterval × E, E) := ⟨fun q => q.2 + (q.1 : ℝ) • s, by fun_prop⟩
    have h3 := val_trackSimplex_eq θ (K := P.comp J) (fun x => by
      show P (x + ((0 : unitInterval) : ℝ) • s) = P (x + ((1 : unitInterval) : ℝ) • s)
      simp [hS' s hs]) z 0
    rw [h s hs (trackSimplex (P.comp J) 0) fun t => congrArg P (zero_add _)] at h3
    have h4 := h1 (trackSimplex J z)
    rw [show P.comp (trackSimplex J z) = trackSimplex (P.comp J) z from rfl, h3,
      eq_inv_mul_iff_mul_eq, mul_one] at h4
    simpa [trackSimplex, J, simplexVertex] using h4.symm
  have h3 : ∀ d ∈ AddSubgroup.closure S, ∀ z, w (z + d) = w z := fun d hd => by
    induction hd using AddSubgroup.closure_induction with
    | mem s hs => exact h2 s hs
    | zero => exact fun z => congrArg w (add_zero z)
    | add a b _ _ ha hb => exact fun z => by rw [← add_assoc, hb, ha]
    | neg a _ ha => exact fun z => by rw [← ha (z + -a), neg_add_cancel_right]
  have h4 : ∀ z z', P z = P z' → w z' = w z := fun z z' hz => by
    rw [← h3 _ (hS z z' hz) z, add_sub_cancel]
  have h5 : ∀ x, ∃ z, P z = x := fun x => by
    obtain ⟨τ, hτ⟩ := hP (ContinuousMap.const _ x)
    exact ⟨τ (simplexVertex 0), DFunLike.congr_fun hτ _⟩
  choose l hl using h5
  refine ⟨fun x => (w (l x))⁻¹, Published2.Links.LocalCoefficients.edgeTwist_ext fun σ => ?_⟩
  obtain ⟨τ, rfl⟩ := hP σ
  rw [h1]
  show _ = (w (l (P (τ _))))⁻¹ * 1 * ((w (l (P (τ _))))⁻¹)⁻¹
  rw [mul_one, inv_inv, h4 _ _ (hl (P (τ (simplexVertex 0)))).symm,
    h4 _ _ (hl (P (τ (simplexVertex 1)))).symm]

end Canon.EdgeTwist

namespace HandleCalculus.Gompf

variable {R : Type} [CommRing R]

/-- **Twists of the tube of a circle in a surface, off the surface**, are trivial up to units at the
points if the turn about the surface and the circle have unit one. -/
theorem exists_eq_gauge_turnPart (θ : EdgeTwist {p : CircleModel // turnPart p.1 ≠ 0} R)
    {K : C(unitInterval × Circle, {p : CircleModel // turnPart p.1 ≠ 0})}
    (hK : ∀ q, (K q : CircleModel) = (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2))
    (h₁ : θ.val (trackSimplex K 1) = 1) (h₂ : θ.val ((K.curry 0).comp circleEdge) = 1) :
    ∃ w, θ = (EdgeTwist.trivial _ R).gauge w := by
  let P : C(ℂ × (ℝ × ℝ), {p : CircleModel // turnPart p.1 ≠ 0}) :=
    ⟨fun z => ⟨(!₂[(Complex.exp z.1).re, (Complex.exp z.1).im, z.2.1], Circle.exp z.2.2),
      Complex.exp_ne_zero z.1⟩, Continuous.subtype_mk (by
        have := Circle.exp.continuous
        fun_prop) _⟩
  have : ContractibleSpace (ClosedSimplex 1) :=
    (convex_stdSimplex ℝ (Fin 2)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (ClosedSimplex 1) :=
    (convex_stdSimplex ℝ (Fin 2)).locallyPathConnectedSpace
  refine exists_eq_gauge θ P (fun σ => ?_)
    (S := {(2 * Real.pi * Complex.I, 0, 0), (0, 0, 2 * Real.pi)}) (fun z z' hz => ?_) ?_ ?_
  · obtain ⟨τ, ⟨-, hτ⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (⟨fun t => ⟨turnPart (σ t).1.1, (σ t).2⟩, Continuous.subtype_mk
        (continuous_turnPart.comp (continuous_fst.comp (continuous_subtype_val.comp σ.continuous)))
          _⟩ : C(ClosedSimplex 1, {z : ℂ // z ≠ 0})) (simplexVertex 0) _
      (Subtype.ext (Complex.exp_log (σ (simplexVertex 0)).2))
    obtain ⟨y, hy⟩ := Circle.exp_surjective (σ (simplexVertex 0)).1.2
    obtain ⟨υ, ⟨-, hυ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (⟨fun t => (σ t).1.2, by fun_prop⟩ : C(ClosedSimplex 1, Circle)) (simplexVertex 0) y hy
    refine ⟨⟨fun t => (τ t, (σ t).1.1 2, υ t), by fun_prop⟩,
      ContinuousMap.ext fun t => Subtype.ext (Prod.ext ?_ (congrFun hυ t))⟩
    have h := congrArg Subtype.val (congrFun hτ t)
    replace h : Complex.exp (τ t) = turnPart (σ t).1.1 := h
    show !₂[(Complex.exp (τ t)).re, (Complex.exp (τ t)).im, (σ t).1.1 2] = (σ t).1.1
    rw [h]
    ext i
    fin_cases i <;> rfl
  · have h0 := congrArg (fun p : {p : CircleModel // turnPart p.1 ≠ 0} => turnPart p.1.1) hz
    have h1 := congrArg (fun p : {p : CircleModel // turnPart p.1 ≠ 0} => p.1.1 2) hz
    have h2 := congrArg (fun p : {p : CircleModel // turnPart p.1 ≠ 0} => p.1.2) hz
    replace h0 : Complex.exp z.1 = Complex.exp z'.1 := h0
    replace h1 : z.2.1 = z'.2.1 := h1
    replace h2 : Circle.exp z.2.2 = Circle.exp z'.2.2 := h2
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h0.symm
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h2.symm
    rw [show z' - z = m • (2 * Real.pi * Complex.I, 0, 0) + n • (0, 0, 2 * Real.pi) from
      Prod.ext (by simp [hm]) (Prod.ext (by simp [h1]) (by simp [hn]))]
    exact add_mem (zsmul_mem (AddSubgroup.subset_closure (mem_insert _ _)) m)
      (zsmul_mem (AddSubgroup.subset_closure (mem_insert_of_mem _ (mem_singleton _))) n)
  · rintro s (rfl | rfl) z
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · simp [P, Complex.exp_add]
      · simp [P]
    · refine Subtype.ext (Prod.ext ?_ ?_)
      · simp [P]
      · simp [P]
  · rintro s (rfl | rfl) γ hγ
    · refine (congrArg θ.val (ContinuousMap.ext fun t => (hγ t).trans
        (Subtype.ext (Eq.trans ?_ (hK (_, 1)).symm)))).trans h₁
      have h3 : Complex.exp (t 1 • (2 * Real.pi * Complex.I)) = Circle.exp (2 * Real.pi * t 1) := by
        rw [Circle.coe_exp, Complex.real_smul]
        push_cast
        ring_nf
      show (!₂[(Complex.exp (t 1 • (2 * Real.pi * Complex.I))).re,
        (Complex.exp (t 1 • (2 * Real.pi * Complex.I))).im, t 1 • (0 : ℝ)],
          Circle.exp (t 1 • 0)) = _
      rw [h3, smul_zero, Circle.exp_zero]
      rfl
    · refine (congrArg θ.val (ContinuousMap.ext fun t => (hγ t).trans
        (Subtype.ext (Eq.trans ?_ (hK (0, circleEdge t)).symm)))).trans h₂
      show (!₂[(Complex.exp (t 1 • 0)).re, (Complex.exp (t 1 • 0)).im, t 1 • (0 : ℝ)],
        Circle.exp (t 1 • (2 * Real.pi))) =
          (turnVector (Circle.exp (2 * Real.pi * (0 : ℝ))), Circle.exp (2 * Real.pi * t 1))
      simp [turnVector, mul_comm]

/-- **A twist near a circle in a surface**, off the surface, without holonomy. -/
theorem exists_potential {Z k : Type} [TopologicalSpace Z] [CommRing k] {T : CircleModel → Z}
    (hT : IsOpenEmbedding T) {U : Set Z} (hU : ∀ p, T p ∈ U ↔ turnPart p.1 ≠ 0)
    {θ : EdgeTwist U k} {K : C(unitInterval × Circle, U)}
    (hK : ∀ q, (K q : Z) = T (turnVector (Circle.exp (2 * Real.pi * q.1)), q.2))
    (h₁ : θ.val (trackSimplex K 1) = 1) (h₂ : θ.val ((K.curry 0).comp circleEdge) = 1) :
    ∃ w : Z → kˣ, ∀ σ : SingularSimplex U 1, (∀ t, (σ t : Z) ∈ range T) →
      θ.val σ = w (σ (simplexVertex 0)) * (w (σ (simplexVertex 1)))⁻¹ := by
  let T₀ : C({p : CircleModel // turnPart p.1 ≠ 0}, U) :=
    ⟨fun p => ⟨T p, (hU p).2 p.2⟩, (hT.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let K₀ : C(unitInterval × Circle, {p : CircleModel // turnPart p.1 ≠ 0}) :=
    ⟨fun q => ⟨(turnVector (Circle.exp (2 * Real.pi * q.1)), q.2),
      (hU _).1 (hK q ▸ (K q).2)⟩, Continuous.subtype_mk (by
        have := continuous_turnVector
        have := Circle.exp.continuous
        fun_prop) _⟩
  have hTK : T₀.comp K₀ = K := ContinuousMap.ext fun q => Subtype.ext (hK q).symm
  rw [← hTK] at h₁ h₂
  obtain ⟨w, hw⟩ := exists_eq_gauge_turnPart (θ.comap T₀) (K := K₀) (fun _ => rfl) h₁ h₂
  refine ⟨extend (fun p : {p : CircleModel // turnPart p.1 ≠ 0} => T p) w 1, fun σ hσ => ?_⟩
  choose τ hτ using hσ
  have hτc : Continuous τ := hT.isEmbedding.continuous_iff.2 (by
    rw [show T ∘ τ = fun t => (σ t : Z) from funext hτ]
    fun_prop)
  let τ' : SingularSimplex {p : CircleModel // turnPart p.1 ≠ 0} 1 :=
    ⟨fun t => ⟨τ t, (hU _).1 (hτ t ▸ (σ t).2)⟩, hτc.subtype_mk _⟩
  have hσ : T₀.comp τ' = σ := ContinuousMap.ext fun t => Subtype.ext (hτ t)
  have he : Injective fun p : {p : CircleModel // turnPart p.1 ≠ 0} => T p :=
    hT.injective.comp Subtype.val_injective
  rw [← hσ]
  have h := congrArg (fun θ => θ.val τ') hw
  refine h.trans ?_
  show w _ * 1 * (w _)⁻¹ = _
  rw [mul_one]
  exact (congrArg₂ (fun a b => a * b⁻¹) (he.extend_apply w 1 _) (he.extend_apply w 1 _)).symm

end HandleCalculus.Gompf
