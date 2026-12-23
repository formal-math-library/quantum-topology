import Canon.Lemmas.Links3.Complex.HermitianLineBundle
import Canon.Lemmas.Links3.Proofs.Complex.LineFields
import Canon.Lemmas.Links3.Proofs.Manifold.ProjectiveTower
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.LineFieldOps

/-!
# Products and pullbacks of line fields

The proof of the Hodge-Riemann relations multiplies line fields, by the products of the coordinates
of their vectors, and pulls them back to the projective bundle of a frame.  The Hermitian line
bundles of the products are the official tensor products, and that of the pullback is the official
pullback along the projection.

## Main results

* `Published3.Links.LineFields.isIsometric_tensor`: the product of two line fields.
* `Published3.Links.LineFields.isIsometric_piTensor`: the product of a finite family.
* `Published3.Links.LineFields.isIsometric_pullback`: the pullback to a projective bundle.
-/

open HodgeRiemann HodgeRiemann.ChartAtlas HodgeRiemann.ChartAtlas.ProjectiveFrame Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.LineFields

open GluedAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}

/-- The transition functions of the bundle of a line field. -/
theorem transition_bundle {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (L : X.LineField F) (σ τ : ι) (x : Space X) : (bundle L).transition σ τ x = ratio L σ τ x :=
  mul_one (ratio L σ τ x)

/-- The squared lengths of the frames of a tensor product are the products of those of the
factors. -/
theorem normSq_tensor {κ : Type*} [Fintype κ] (L : κ → HermitianLineBundle (Fin d → ℂ) (Space X))
    (i : (HermitianLineBundle.tensor L).Index) (x : Space X) :
    (HermitianLineBundle.tensor L).normSq i x = ∏ k, (L k).normSq (i k) x := rfl

/-! ### Products -/

section Tensor

variable {m n : Type} [Fintype m] [Fintype n] (L : X.LineField (EuclideanSpace ℂ m))
  (M : X.LineField (EuclideanSpace ℂ n))

/-- The length of a vector of the product of two line fields is the product of the lengths. -/
theorem norm_sq_tensor (σ : ι) (z : Fin d → ℂ) :
    ‖(L.tensor M).vec σ z‖ ^ 2 = ‖L.vec σ z‖ ^ 2 * ‖M.vec σ z‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h := LineField.inner_tensor L L M M σ z
  simp only [inner_self_eq_norm_sq_to_K] at h
  push_cast
  exact h

/-- **Products of two line fields.**  The Hermitian line bundle of the product is isometric to the
tensor product of the two Hermitian line bundles. -/
theorem isIsometric_tensor : (bundle (L.tensor M)).IsIsometric (.tensor ![bundle L, bundle M]) := by
  refine isIsometric_bundle (fun σ => Fin.cons σ (Fin.cons σ finZeroElim))
    (fun σ x hx => mem_iInter.2 fun k => ?_) (fun σ τ x hx => ?_) fun σ x _ => ?_
  · fin_cases k <;> exact hx
  · refine Eq.trans ?_ (congrArg (· • frame (L.tensor M) τ x)
      ((HermitianLineBundle.transition_tensor _ _ _ _).trans ((Fin.prod_univ_two _).trans
        (congrArg₂ (· * ·) (transition_bundle L σ τ x) (transition_bundle M σ τ x)))).symm)
    refine PiLp.ext fun p => ?_
    have h1 := congrArg (fun v => v.ofLp p.1) (frame_eq L hx)
    have h2 := congrArg (fun v => v.ofLp p.2) (frame_eq M hx)
    exact (congrArg₂ (· * ·) h1 h2).trans (mul_mul_mul_comm _ _ _ _)
  · refine Eq.trans ?_ ((normSq_tensor _ _ _).trans (Fin.prod_univ_two _)).symm
    exact norm_sq_tensor L M σ (chart X σ x)

end Tensor

section PiTensor

variable {G : Type} [Fintype G] [DecidableEq G] {q : G → Type} [∀ g, Fintype (q g)]
  (L : ∀ g, X.LineField (EuclideanSpace ℂ (q g)))

/-- The length of a vector of the product is the product of the lengths. -/
theorem norm_sq_piTensor (σ : ι) (z : Fin d → ℂ) :
    ‖(LineField.piTensor L).vec σ z‖ ^ 2 = ∏ g, ‖(L g).vec σ z‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h := LineField.inner_piTensorVec (fun g => (L g).vec σ z) fun g => (L g).vec σ z
  simp only [inner_self_eq_norm_sq_to_K] at h
  push_cast
  exact h

/-- **Products of line fields.**  The Hermitian line bundle of the product of a finite family is
isometric to the tensor product of the Hermitian line bundles. -/
theorem isIsometric_piTensor :
    (bundle (LineField.piTensor L)).IsIsometric (.tensor fun g => bundle (L g)) := by
  refine isIsometric_bundle (fun σ _ => σ) (fun σ x hx => mem_iInter.2 fun _ => hx)
    (fun σ τ x hx => ?_) fun σ x _ => norm_sq_piTensor L σ (chart X σ x)
  refine Eq.trans (PiLp.ext fun f => ?_) (congrArg (· • frame (LineField.piTensor L) τ x)
    ((HermitianLineBundle.transition_tensor _ _ _ _).trans
      (Finset.prod_congr rfl fun g _ => transition_bundle (L g) σ τ x)).symm)
  change ∏ g, (frame (L g) σ x) (f g) = _ * ∏ g, (frame (L g) τ x) (f g)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun g _ => congrArg (fun v => v.ofLp (f g)) (frame_eq (L g) hx)

end PiTensor

/-! ### Pullbacks -/

section Pullback

variable {m : Type} [Fintype m] {r : ℕ} (P : ProjectiveFrame X m r)

/-- The projection of the projective bundle of a frame, as a map of the glued spaces. -/
def proj : Space P.step → Space X :=
  Quotient.lift (fun q => param X q.1.1 (baseProj d r q.2)) fun p q h =>
    param_eq_param.2 ⟨h.1.1, by rw [← h.2, ← P.baseProj_stepTrans]; rfl⟩

theorem proj_param (p : ι × Fin (r + 1)) (w : Fin (d + r) → ℂ) :
    proj P (param P.step p w) = param X p.1 (baseProj d r w) := rfl

/-- It is the projection of the official projective bundle. -/
theorem proj_eq (x : Space P.step) : proj P x = (ProjectiveTower.toOfficial P x).proj := by
  obtain ⟨p, w, rfl⟩ := exists_param x
  rw [ProjectiveTower.toOfficial_param]
  rfl

/-- The coordinates of the projection of a point. -/
theorem chart_proj {p : ι × Fin (r + 1)} {x : Space P.step} (hx : x ∈ range (param P.step p)) :
    chart X p.1 (proj P x) = baseProj d r (chart P.step p x) := by
  obtain ⟨w, rfl⟩ := hx
  rw [proj_param, chart_param, chart_param]

/-- The projection is holomorphic. -/
theorem contMDiff_proj : ContMDiff 𝓘(ℂ, Fin (d + r) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (proj P) := by
  intro x
  obtain ⟨p, w, rfl⟩ := exists_param x
  refine ContMDiffOn.contMDiffAt (ContMDiffOn.congr
    (((contMDiff_param_complex (X := X) (σ := p.1)).comp (baseProj d r).contMDiff).comp_contMDiffOn
      (contMDiffOn_chart_complex (X := P.step) (σ := p))) ?_)
    (isOpenEmbedding_param.isOpen_range.mem_nhds ⟨w, rfl⟩)
  rintro _ ⟨w, rfl⟩
  rw [Function.comp_apply, Function.comp_apply, chart_param, proj_param]

/-- **Pullbacks of line fields.**  The Hermitian line bundle of the pullback of a line field to the
projective bundle of a frame is isometric to the pullback along the projection. -/
theorem isIsometric_pullback {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (L : X.LineField F) :
    (bundle (L.pullback P)).IsIsometric ((bundle L).pullback (proj P) (contMDiff_proj P)) := by
  have hvec {p : ι × Fin (r + 1)} {x : Space P.step} (hx : x ∈ range (param P.step p)) :
      frame (L.pullback P) p x = frame L p.1 (proj P x) :=
    congrArg (L.vec p.1) (chart_proj P hx).symm
  have hU {p : ι × Fin (r + 1)} {x : Space P.step} (hx : x ∈ range (param P.step p)) :
      proj P x ∈ range (param X p.1) := by
    obtain ⟨w, rfl⟩ := hx
    exact ⟨_, rfl⟩
  refine isIsometric_bundle Prod.fst (fun p x => hU) (fun p q x hx => ?_) fun p x hx =>
    congrArg (‖·‖ ^ 2) (hvec hx)
  rw [hvec hx.1, hvec hx.2]
  exact (frame_eq L ⟨hU hx.1, hU hx.2⟩).trans (congrArg (· • frame L q.1 (proj P x))
    ((HermitianLineBundle.transition_pullback _ _ _ _ _ _).trans (transition_bundle L _ _ _)).symm)

end Pullback

end Published3.Links.LineFields
