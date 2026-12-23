/-
The symplectic quotient with its prequantum line bundle: existence and uniqueness.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Moduli
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Quotient
import Canon.Lemmas.Manifold.HermitianLineConnection.Transport
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.CurvatureMomentMap

/-!
# Uniqueness of the descended Chern–Simons line bundle

The classes of the flat connections whose lines descend are the symplectic quotient of the
connections by the gauge group.  For a compact group they carry a Hermitian line bundle with
connection that the Chern–Simons lines induce, and this line bundle is unique.

## Main results

* `ChernSimons.IsPrequantumQuotient.isSymplecticManifold`: the classes are the symplectic quotient.
* `ChernSimons.exists_isPrequantumQuotient`: existence for a compact group.
* `ChernSimons.IsPrequantumQuotient.existsUnique_isometry`: uniqueness.
-/

open Bundle MulOpposite Set FurtherTheorems.ChernSimonsMomentMap
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

/-- **Existence.** For a compact group the classes of the flat connections whose lines descend are a
Hausdorff manifold with countable base that has an induced prequantum line bundle. -/
theorem exists_isPrequantumQuotient [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    (D : UniversalData I G ξ lam) (P : SurfaceBundle I G) :
    ∃ (n : ℕ) (_ : TopologicalSpace (StarModuli D P))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P))
      (_ : IsManifold (𝓡 n) ∞ (StarModuli D P)),
      T2Space (StarModuli D P) ∧ SecondCountableTopology (StarModuli D P) ∧
        ∃ dπ B Φ ωbar, IsPrequantumQuotient (n := n) D P dπ B Φ ωbar := by
  obtain ⟨w, hw, -⟩ := exists_atiyahBottForm P D.form
  obtain ⟨n, top, ht2, hsc, hch, hman, dπ, hbase⟩ := StarModuli.exists_moduli D P
  obtain ⟨wbar, B, Φ, h, -⟩ := FurtherTheory.ChernSimons.exists_isPrequantumQuotient
    ((neg_neg w).symm ▸ hw) hbase
  exact ⟨n, top, hch, hman, ht2, hsc, dπ, B, Φ, _, h⟩

namespace IsPrequantumQuotient

variable {D : UniversalData I G ξ lam} {P : SurfaceBundle I G} {n : ℕ}
  [TopologicalSpace (StarModuli D P)] [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)]
  {dπ dπ' : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)}
  {B B' : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P)}
  {Φ : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection ≃ₗ[ℂ]
      B.Line (StarModuli.mk D P A)}
  {Φ' : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection ≃ₗ[ℂ]
      B'.Line (StarModuli.mk D P A)}
  {ωbar ωbar' : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ}

/-- Along the classes of a smooth family a parallel section follows the transports of the
Chern–Simons lines. -/
private theorem apply_eq (h : IsPrequantumQuotient D P dπ B Φ ωbar) {γ : ℝ → flatStar D P}
    (hγ : P.IsSmoothFamily fun t => (γ t).1) {u : ∀ t, B.Line (StarModuli.mk D P (γ t))}
    (hu : B.IsParallel (fun t => StarModuli.mk D P (γ t)) u) {t : ℝ}
    {T : D.line (P.field (γ 0).1).surface.orientation (P.field (γ 0).1).connection →ₗ[ℂ]
      D.line (P.field (γ t).1).surface.orientation (P.field (γ t).1).connection}
    (hT : IsTransport D P (fun t => (γ t).1) 0 t T) {σ} (h0 : u 0 = Φ (γ 0) σ) :
    u t = Φ (γ t) (T σ) := by
  obtain ⟨v, hv, hv0, hvt⟩ := h.2.2.2.1 γ hγ 0 t T hT σ
  rw [← hvt]
  exact Manifold.HermitianLineConnection.IsParallelOn.eqOn (J := univ) (fun t _ => hu t)
    (fun t _ => hv t) (h.1.1 ℝ γ hγ).continuous isOpen_univ ordConnected_univ (mem_univ 0)
    (mem_univ t) (h0.trans hv0.symm)

/-- An isometry over the Chern–Simons lines carries parallel sections to parallel ones. -/
private theorem isParallel_map (h : IsPrequantumQuotient D P dπ B Φ ωbar)
    (h' : IsPrequantumQuotient D P dπ' B' Φ' ωbar') {J : ∀ m, B.Line m ≃ₗᵢ[ℂ] B'.Line m}
    (hJ : ∀ A σ, J (StarModuli.mk D P A) (Φ A σ) = Φ' A σ) {γ : ℝ → flatStar D P}
    (hγ : P.IsSmoothFamily fun t => (γ t).1) {u : ∀ t, B.Line (StarModuli.mk D P (γ t))}
    (hu : B.IsParallel (fun t => StarModuli.mk D P (γ t)) u) :
    B'.IsParallel (fun t => StarModuli.mk D P (γ t)) fun t => J _ (u t) := by
  obtain ⟨σ, hσ⟩ := (Φ (γ 0)).surjective (u 0)
  obtain ⟨T₀, hT₀, -⟩ := exists_isTransport (D := D) hγ 0 0
  obtain ⟨v, hv, hv0, -⟩ := h'.2.2.2.1 γ hγ 0 0 T₀ hT₀ σ
  convert hv using 2 with t
  obtain ⟨T, hT, -⟩ := exists_isTransport (D := D) hγ 0 t
  rw [h.apply_eq hγ hu hT hσ.symm, hJ, h'.apply_eq hγ hv hT hv0]

/-- **Uniqueness.** Exactly one family of isometries carries one descended line bundle to another
one over the Chern–Simons lines, and it identifies their connections: along the classes of a smooth
family of connections it carries parallel sections to parallel sections, both ways. -/
theorem existsUnique_isometry (h : IsPrequantumQuotient D P dπ B Φ ωbar)
    (h' : IsPrequantumQuotient D P dπ' B' Φ' ωbar') :
    ∃! J : ∀ m, B.Line m ≃ₗᵢ[ℂ] B'.Line m,
      (∀ A σ, J (StarModuli.mk D P A) (Φ A σ) = Φ' A σ) ∧
      ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ u,
        B.IsParallel (fun t => StarModuli.mk D P (γ t)) u ↔
          B'.IsParallel (fun t => StarModuli.mk D P (γ t)) fun t => J _ (u t) := by
  have hJ (m : StarModuli D P) : ∃ J : B.Line m ≃ₗᵢ[ℂ] B'.Line m, ∀ A σ x y,
      (⟨m, x⟩ : Σ m, B.Line m) = ⟨StarModuli.mk D P A, Φ A σ⟩ →
        (⟨m, y⟩ : Σ m, B'.Line m) = ⟨StarModuli.mk D P A, Φ' A σ⟩ → J x = y := by
    obtain ⟨A₀, rfl⟩ : ∃ A₀, StarModuli.mk D P A₀ = m := Quot.exists_rep m
    have hn (x : B.Line (StarModuli.mk D P A₀)) : ‖((Φ A₀).symm.trans (Φ' A₀)) x‖ = ‖x‖ := by
      obtain ⟨σ, rfl⟩ := (Φ A₀).surjective x
      obtain ⟨⟨F⟩, ⟨z⟩⟩ := exists_classifying_cycle D (P.field A₀.1)
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, h.2.1 A₀ σ F z, h'.2.1 A₀ σ F z]
    refine ⟨⟨_, hn⟩, fun A σ x y hx hy => ?_⟩
    have e : StarModuli.mk D P A₀ = StarModuli.mk D P A := (Sigma.mk.inj_iff.1 hx).1
    obtain ⟨φ, hφ⟩ := StarModuli.exists_gauge e
    obtain ⟨Ψ, hΨ, -⟩ := exists_isGaugeLift D hφ
    have hx' : x = Φ A₀ (Ψ σ) :=
      eq_of_heq (Sigma.mk.inj_iff.1 (hx.trans (h.2.2.1 A₀ A φ Ψ hφ hΨ σ).symm)).2
    have hy' : y = Φ' A₀ (Ψ σ) :=
      eq_of_heq (Sigma.mk.inj_iff.1 (hy.trans (h'.2.2.1 A₀ A φ Ψ hφ hΨ σ).symm)).2
    rw [hx', hy']
    exact congrArg (Φ' A₀) ((Φ A₀).symm_apply_apply _)
  choose J hJ using hJ
  have hJ (A σ) : J (StarModuli.mk D P A) (Φ A σ) = Φ' A σ := hJ _ A σ _ _ rfl rfl
  refine ⟨J, ⟨hJ, fun γ hγ u => ⟨h.isParallel_map h' hJ hγ, fun hu => ?_⟩⟩, fun K hK =>
    funext fun m => ?_⟩
  · simpa using h'.isParallel_map h (J := fun m => (J m).symm)
      (fun A σ => by rw [← hJ, LinearIsometryEquiv.symm_apply_apply]) hγ hu
  · obtain ⟨A, rfl⟩ : ∃ A, StarModuli.mk D P A = m := Quot.exists_rep m
    refine LinearIsometryEquiv.ext fun x => ?_
    obtain ⟨σ, rfl⟩ := (Φ A).surjective x
    exact (hK.1 A σ).trans (hJ A σ).symm

/-- **The classes are a symplectic quotient**: that of the connections by the gauge group at the
zero level of the curvature, over the flat connections whose lines descend. -/
theorem isSymplecticManifold [T2Space (StarModuli D P)] [SecondCountableTopology (StarModuli D P)]
    (h : IsPrequantumQuotient D P dπ B Φ ωbar) {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm P D.form w)
    {μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ} (hμ : IsCurvatureMomentMap P D.form μ)
    (hD : IsNondegenerateForm D.form) : IsSymplecticManifold w μ (flatStar D P) := by
  obtain ⟨⟨hmk, hsec, hdπ, -⟩, -, -, -, -, ⟨hs, hc, ⟨w₀, hw₀, hform⟩, hn⟩, -⟩ := h
  obtain rfl : w = w₀ := neg_injective
    (IsAtiyahBottForm.unique ((neg_neg w).symm ▸ hw) ((neg_neg w₀).symm ▸ hw₀))
  -- the classes are those of the gauge group on the flat connections whose lines descend
  let top : TopologicalSpace (P.GaugeClasses (flatStar D P)) := ‹TopologicalSpace (StarModuli D P)›
  let charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) (P.GaugeClasses (flatStar D P)) :=
    ‹ChartedSpace _ (StarModuli D P)›
  have smooth : IsManifold (𝓡 n) ∞ (P.GaugeClasses (flatStar D P)) :=
    ‹IsManifold _ _ (StarModuli D P)›
  have hT2 : T2Space (P.GaugeClasses (flatStar D P)) := ‹T2Space (StarModuli D P)›
  have hbase : SecondCountableTopology (P.GaugeClasses (flatStar D P)) :=
    ‹SecondCountableTopology (StarModuli D P)›
  refine isSymplecticManifold_of_representatives (T := flatStar D P) (β := ωbar) ?_ hsec
    (fun _ _ => hmk _ _) ⟨hs, hc, hn hD⟩ fun k γ hγ v x y a b ha hb => ?_
  · exact (sep_eq_self_iff_mem_true.2 fun A hA => (hμ.eq_zero_iff hD A).2 hA.1).symm
  · have hflat {z c} (hz : P.HasVariation (fun v => (γ v).1) v z c) :=
      FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hγ (fun v => (γ v).2.1) hz
    have hd {z c} (hz : P.HasVariation (fun v => (γ v).1) v z c) :=
      StarModuli.mfderiv_mk hdπ hγ (hmk _ γ hγ) hz
    exact (congrArg₂ (fun x y => ωbar (StarModuli.mk D P (γ v)) ![x, y]) (hd ha) (hd hb)).trans
      (hform (γ v) a b (hflat ha) (hflat hb))

end IsPrequantumQuotient

end ChernSimons

end
