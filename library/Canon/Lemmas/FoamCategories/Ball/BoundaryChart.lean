/-
Charts of the boundary of a linked ball are diffeomorphisms from the boundary less a point to space.
-/
import Canon.FoamCategories.Ball.Linked
import Canon.Lemmas.Manifold.BoundaryLift
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Manifold.Orientation.Euclidean

/-!
# Charts of the boundary of a linked ball

A chart of the boundary of a linked ball `X` is recorded by a map from `ℝ³` to `X`.  Let the
oriented 3-manifold `S` be the boundary of `X`, by the map `j`.  Then the charts off the link are
the orientation-preserving diffeomorphisms between `ℝ³` and `S` less a point off the link.

## Main result

* `FoamCat.BallLink.isChart_iff_exists_diffeomorph`
-/

open scoped Manifold ContDiff
open Module Function Set TopologicalSpace

noncomputable section

namespace FoamCat

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [IsManifold (𝓡 3) ∞ S] {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oS : Manifold.Orientation (𝓡 3) S} {oW : Manifold.Orientation (𝓡∂ 4) W}
  {j : S → W}

/-- An outward vector and the image of a basis of the tangent space of the boundary are a basis. -/
theorem exists_basis_of_isOutwardPointing (h : oS.IsBoundary j oW) {y : S}
    {ν : TangentSpace (𝓡∂ 4) (j y)} (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (j y) ν)
    (B : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y))
    (hr : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4))) :
    ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡∂ 4) (j y)),
      c (Fin.cast hr 0) = ν ∧ ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))),
        c (Fin.cast hr i.succ) = mfderiv (𝓡 3) (𝓡∂ 4) j y (B i) := by
  have hli : LinearIndependent ℝ (Fin.cons ν fun i => mfderiv (𝓡 3) (𝓡∂ 4) j y (B i) :
      Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) → TangentSpace (𝓡∂ 4) (j y)) := by
    refine linearIndependent_finCons.2 ⟨B.linearIndependent.map' _
      (LinearMap.ker_eq_bot.2 (h.2.2.2.1 y)), fun hmem => ?_⟩
    have hle : Submodule.span ℝ (range fun i => mfderiv (𝓡 3) (𝓡∂ 4) j y (B i)) ≤
        LinearMap.range (mfderiv (𝓡 3) (𝓡∂ 4) j y).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨B i, rfl⟩
    exact hν.notMem_range_mfderiv BoundarylessManifold.isInteriorPoint
      ((h.1 y).mdifferentiableAt (by simp)) (hle hmem)
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := ⟨Fin.cast hr 0⟩
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡∂ 4) (j y)) :=
    basisOfLinearIndependentOfCardEqFinrank
      (hli.comp (Fin.cast hr.symm) (Fin.cast_injective _)) (Fintype.card_fin _)
  have hc := fun k => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (hli.comp (Fin.cast hr.symm) (Fin.cast_injective _)) (Fintype.card_fin _)) k
  exact ⟨c, hc _, fun i => hc _⟩

/-- A map into an oriented boundary preserves orientation at a point where its differential is
injective exactly if it carries the standard basis, after an outward vector, to a positive basis. -/
theorem preservesAt_iff_forall_isPositiveFrame (h : oS.IsBoundary j oW)
    {b : EuclideanSpace ℝ (Fin 3) → S} {x : EuclideanSpace ℝ (Fin 3)}
    (hb : MDifferentiableAt (𝓡 3) (𝓡 3) b x) (hd : Injective (mfderiv (𝓡 3) (𝓡 3) b x)) :
    (Manifold.Orientation.euclidean 3).PreservesAt oS b x ↔
      ∀ ν : TangentSpace (𝓡∂ 4) (j (b x)), Manifold.IsOutwardPointing (𝓡∂ 4) (j (b x)) ν →
        IsPositiveFrame oW (j (b x)) (Fin.cons ν fun i =>
          mfderiv (𝓡 3) (𝓡∂ 4) (j ∘ b) x (EuclideanSpace.single i (1 : ℝ))) := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) b x
  let A' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofInjectiveEndo D.toLinearMap hd
  let A : TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) (b x) := A'
  have hA : ∀ v, A v = mfderiv (𝓡 3) (𝓡 3) b x v := fun _ => rfl
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  let B₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex σ
  let B := B₀.map A
  have hB : (Manifold.Orientation.euclidean 3).PreservesAt oS b x ↔
      B.orientation = oS.toFun (b x) := by
    have h₀ : B.orientation = _root_.Orientation.map _ A
        ((Manifold.Orientation.euclidean 3).toFun x) :=
      (Basis.orientation_map B₀ A).trans (congrArg _ (Basis.orientation_reindex _ σ))
    rw [h₀]
    constructor
    · rintro ⟨A₁, hA₁, ho⟩
      obtain rfl : A₁ = A := LinearEquiv.ext fun v => (hA₁ v).trans (hA v).symm
      exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans ho
    · exact fun ho => ⟨A, hA, (Manifold.Orientation.reindex_finCongr_self _ _).trans ho⟩
  have hv (i : Fin 3) : mfderiv (𝓡 3) (𝓡∂ 4) j (b x) (B (σ i)) =
      mfderiv (𝓡 3) (𝓡∂ 4) (j ∘ b) x (EuclideanSpace.single i (1 : ℝ)) := by
    have hB' : B (σ i) = mfderiv (𝓡 3) (𝓡 3) b x (EuclideanSpace.single i (1 : ℝ)) := by
      have hs : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex σ (σ i) =
          EuclideanSpace.single i (1 : ℝ) := by
        simp
      exact (Basis.map_apply B₀ A _).trans ((hA _).trans (congrArg _ hs))
    rw [hB', mfderiv_comp x ((h.1 _).mdifferentiableAt (by simp)) hb]
    rfl
  obtain ⟨hr, hor⟩ := h.2.2.2.2
  rw [hB]
  constructor
  · intro hBo ν hν
    obtain ⟨c, hc0, hc⟩ := exists_basis_of_isOutwardPointing h hν B hr
    refine ⟨c, fun i => ?_, (hor (b x) B c (hc0 ▸ hν) hc).1 hBo⟩
    refine Fin.cases hc0 (fun i => (hc (σ i)).trans (hv i)) i
  · intro hf
    obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing
      (show (𝓡∂ 4).IsBoundaryPoint (j (b x)) from h.2.2.1.subset (mem_range_self (b x)))
    obtain ⟨c, hc, hco⟩ := hf ν hν
    refine (hor (b x) B c (hc 0 ▸ hν) fun i => ?_).2 hco
    exact (hc (σ.symm i).succ).trans ((hv (σ.symm i)).symm.trans (by rw [σ.apply_symm_apply]))

/-- Let the oriented 3-manifold `S` be the boundary of the linked ball `X`, by the smooth map `j`.
The charts of the boundary of `X` at a point `q` of `S` off the link are the orientation-preserving
diffeomorphisms between `ℝ³` and `S` less `q`. -/
theorem BallLink.isChart_iff_exists_diffeomorph [T2Space S] {X : BallLink} {j : S → X.space}
    (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (h : oS.IsBoundary j X.orientation) (q : S)
    (ψ : EuclideanSpace ℝ (Fin 3) → X.space) :
    X.IsChart (j q) ψ ↔ j q ∉ X.link.carrier ∧
      ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ (⟨{q}ᶜ, isOpen_compl_singleton⟩ : Opens S),
        (Manifold.Orientation.euclidean 3).Preserves oS (fun x => (φ x : S)) ∧
          ∀ x, ψ x = j (φ x) := by
  have hcomp (b : EuclideanSpace ℝ (Fin 3) → S) (hb : ContMDiff (𝓡 3) (𝓡 3) ∞ b) (x) :
      mfderiv (𝓡 3) (𝓡∂ 4) (j ∘ b) x =
        (mfderiv (𝓡 3) (𝓡∂ 4) j (b x)).comp (mfderiv (𝓡 3) (𝓡 3) b x) :=
    mfderiv_comp x ((h.1 _).mdifferentiableAt (by simp)) ((hb x).mdifferentiableAt (by simp))
  have hval (f : EuclideanSpace ℝ (Fin 3) → (⟨{q}ᶜ, isOpen_compl_singleton⟩ : Opens S))
      (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (x) :
      mfderiv (𝓡 3) (𝓡 3) (fun x => (f x : S)) x = mfderiv (𝓡 3) (𝓡 3) f x := by
    refine (mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      ((hf x).mdifferentiableAt (by simp))).trans ?_
    rw [Manifold.mfderiv_opens_subtype_val]
    rfl
  constructor
  · rintro ⟨-, hq, hψ, hinj, hd, hr, ho⟩
    have hex (x) : ∃ y : (⟨{q}ᶜ, isOpen_compl_singleton⟩ : Opens S), j y = ψ x := by
      have hx : ψ x ∈ (𝓡∂ 4).boundary X.space \ {j q} := hr ▸ mem_range_self x
      obtain ⟨y, hy⟩ := h.2.2.1.superset hx.1
      exact ⟨⟨y, fun hyq => hx.2 (hy ▸ congrArg j hyq)⟩, hy⟩
    choose f hf using hex
    obtain rfl : j ∘ (fun x => (f x : S)) = ψ := funext hf
    have hb := h.contMDiff_of_comp hj hψ
    have hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f := Manifold.contMDiff_opens_iff.2 hb
    have hbd (x) : Injective (mfderiv (𝓡 3) (𝓡 3) (fun x => (f x : S)) x) := by
      have := hd x
      rw [hcomp _ hb] at this
      exact Injective.of_comp this
    have hbij : Bijective f := by
      refine ⟨fun x y hxy => hinj (congrArg (fun z => j (Subtype.val z)) hxy), fun y => ?_⟩
      obtain ⟨x, hx⟩ := hr.superset ⟨h.2.2.1.subset (mem_range_self (y : S)),
        fun hy => y.2 (h.2.1.injective hy)⟩
      exact ⟨x, Subtype.ext (h.2.1.injective hx)⟩
    have hfd (x) : Bijective (mfderiv (𝓡 3) (𝓡 3) f x) := by
      have hi := hbd x
      rw [hval f hfs] at hi
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) f x
      exact ⟨hi, LinearMap.surjective_of_injective (f := D.toLinearMap) hi⟩
    obtain ⟨φ, rfl⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hfs hbij hfd
    exact ⟨hq, φ, fun x => (preservesAt_iff_forall_isPositiveFrame h
      ((hb x).mdifferentiableAt (by simp)) (hbd x)).2 (ho x), fun _ => rfl⟩
  · rintro ⟨hq, φ, ho, hφ⟩
    obtain rfl : ψ = j ∘ (fun x => (φ x : S)) := funext hφ
    have hb : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x => (φ x : S)) :=
      contMDiff_subtype_val.comp φ.contMDiff
    have hbd (x) : Injective (mfderiv (𝓡 3) (𝓡 3) (fun x => (φ x : S)) x) := by
      rw [hval _ φ.contMDiff]
      exact (φ.mfderivToContinuousLinearEquiv (by simp) x).injective
    refine ⟨h.2.2.1.subset (mem_range_self q), hq, hj.comp hb, h.2.1.injective.comp
      (Subtype.val_injective.comp φ.injective), fun x => ?_, ?_, fun x =>
        (preservesAt_iff_forall_isPositiveFrame h ((hb x).mdifferentiableAt (by simp))
          (hbd x)).1 (ho x)⟩
    · rw [hcomp _ hb]
      exact (h.2.2.2.1 _).comp (hbd x)
    · have hφr : range (fun x => (φ x : S)) = {q}ᶜ :=
        (φ.surjective.range_comp Subtype.val).trans Subtype.range_coe
      rw [range_comp, hφr, ← h.2.2.1, ← image_singleton,
        image_compl_eq_range_sdiff_image h.2.1.injective]

end FoamCat
