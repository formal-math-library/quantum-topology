/-
Instanton homology measures surfaces.
-/
import Canon.Bridge.Proofs.Export.Skein.ClosedSurfaceType
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Lines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.DoubleProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LevelCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.OddDouble
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.StraightPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.LoopClasses
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar
import Canon.Lemmas.Surface.TypeEuler

/-!
# Instanton homology measures surfaces

The weights of instanton homology obey the laws of a theory that measures surfaces.  The bound is
taken for a surface bundle, since the double of a bundle is a product; and if it is taken on the
double of the complement of a fibre then it is taken on the manifold.  Both follow from excision.

## Main results

* `FurtherProofs.InstantonKnot.Laws.isSurfaceTheory`
-/

noncomputable section

open Set Filter Function Topology Complex Module
open scoped Manifold ContDiff ComplexConjugate TensorProduct

namespace FurtherProofs.InstantonKnot

open AlgebraicTopology AdmissibleFloer PropertyP InstantonFloer.Admissible

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {w : Set N} {E : N → ℂ} {o : Manifold.Orientation (𝓡 3) N}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] {J : S × ℝ → N}
  {ρ r : ℝ} {g : ℕ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A closed curve is odd on a surface that it crosses an odd number of times. -/
theorem IsOddSurface.isOdd [T2Space N] {θ : N → ℂ} (h : IsOddSurface w θ g) : IsOdd w θ := by
  obtain ⟨n, c, h1, h2, h3, h4⟩ := id h.isTransverseCurve
  have hc : IsCircles w c := ⟨h1, h2, h3, fun k t => (h4 k t).1⟩
  choose m hm using fun k => exists_hasDegree_circle h.toIsCircleMap (c k)
  exact ⟨n, c, m, hc, hm, (hc.odd_ncard_iff h.toIsCircleMap h.isTransverseCurve hm).1 h.odd_ncard⟩

/-- The genus of a fibre. -/
theorem IsConnectedFibre.exists_genus [T2Space N] (hE : IsConnectedFibre E) (hJ : IsCollar E J ρ)
    (hρ : ρ < Real.pi) (o : Manifold.Orientation (𝓡 3) N) :
    ∃ g, Surface.IsOfType S g 0 0 ∧ 2 ≤ g ∧ complexity E = 2 * g - 2 := by
  obtain ⟨oS⟩ := hJ.nonempty_orientation hρ.le hE.contMDiff o
  obtain ⟨g, hg⟩ := Export.exists_isOfType_of_compactSpace oS
  refine ⟨g, hg, two_le_genus hg (hJ.hasDualCurves hρ.le hE.hasDualCurves), ?_⟩
  rw [hJ.complexity_eq, hg.eulerCharacteristic_eq_of_compact.2]
  push_cast
  ring

/-- If a tensor product is a line then so is the first factor. -/
private theorem finrank_le_one_of_bijOn {A P B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup B] [Module ℂ B]
    {U : Submodule ℂ A} {U' : Submodule ℂ P} {V : Submodule ℂ B} {e : A →ₗ[ℂ] P →ₗ[ℂ] B}
    (he : BijOn (TensorProduct.lift e) (Submodule.map₂ (TensorProduct.mk ℂ A P) U U') V)
    (h : finrank ℂ V = 1) : finrank ℂ U ≤ 1 := by
  have : FiniteDimensional ℂ V := .of_finrank_pos (h ▸ one_pos)
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ U', y ≠ 0 := by
    refine (Submodule.ne_bot_iff _).1 fun h1 => ?_
    have h2 : V = ⊥ := (Submodule.eq_bot_iff _).2 fun z hz => by
      obtain ⟨x, hx, rfl⟩ := he.surjOn hz
      rw [h1, Submodule.map₂_bot_right] at hx
      rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
    rw [h2, finrank_bot] at h
    exact zero_ne_one h
  have h1 : ∀ x ∈ U, x ⊗ₜ[ℂ] y ∈ Submodule.map₂ (TensorProduct.mk ℂ A P) U U' := fun x hx =>
    Submodule.apply_mem_map₂ _ hx hy
  refine h ▸ LinearMap.finrank_le_finrank_of_injective
    (f := ((e.flip y).domRestrict U).codRestrict V fun x => he.mapsTo (h1 x x.2))
    ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℂ P, φ y ≠ 0 := by
    by_contra! h2
    exact hy0 ((forall_dual_apply_eq_zero_iff ℂ y).1 h2)
  have h2 : (x : A) ⊗ₜ[ℂ] y = 0 := he.injOn (h1 x x.2) (zero_mem _)
    ((congrArg Subtype.val hx).trans (map_zero _).symm)
  have h3 := congrArg ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ φ.lTensor A) h2
  have h4 : φ y • (x : A) = 0 := by simpa using h3
  exact Subtype.ext ((smul_eq_zero.1 h4).resolve_left hφ)

private theorem ne_bot_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ V} (h : finrank ℂ U = 1) : U ≠ ⊥ := by
  rintro rfl
  simp at h

omit [IsManifold (𝓡 3) ∞ N] in
/-- A homomorphism takes the same value on a map to the circle after a quarter turn. -/
theorem IsAdditive.apply_neg_I_mul {A : Type*} [AddCommGroup A] {K : (N → ℂ) → A}
    (hK : IsAdditive K) (hE : IsCircleMap E) : K (fun y => -I * E y) = K E := by
  have h : Complex.exp ((-(Real.pi / 2) : ℝ) * I) = -I := by
    rw [ofReal_neg, ofReal_div, ofReal_ofNat, neg_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]
  simp only [← h]
  rw [hK.mul (.exp contMDiff_const) hE, hK.exp contMDiff_const, zero_add]

variable (L : Laws)
include L

section Excision

variable {A P B : Marked} (X : Excision A P B) {b : FloerData B.orientation B.curve}
  (d : OrientationData b) {θ : A.Y → ℂ} {η : P.Y → ℂ} {ζ : B.Y → ℂ} (hg : X.genus = g)
  (hθ : X.dualLeft = θ) (hη : X.dualRight = η) (hζ : X.dual = ζ)
include hg hθ hζ

/-- The bound is taken on the first piece if it is on the whole. -/
theorem Laws.exists_topEigenspace_ne_bot (h : topEigenspace (d.muOfMap ζ) d.muPoint g ≠ ⊥) :
    ∃ (a : FloerData A.orientation A.curve) (d' : OrientationData a),
      topEigenspace (d'.muOfMap θ) d'.muPoint g ≠ ⊥ := by
  subst hg hθ hζ
  obtain ⟨a₁, ⟨d₁⟩⟩ := L.exists_data A
  obtain ⟨a₂, ⟨d₂⟩⟩ := L.exists_data P
  obtain ⟨e, -, he, -⟩ := L.excision X d₁ d₂ d
  refine ⟨a₁, d₁, fun h1 => h ((Submodule.eq_bot_iff _).2 fun y hy => ?_)⟩
  obtain ⟨x, hx, rfl⟩ := he.surjOn hy
  rw [h1, Submodule.map₂_bot_left] at hx
  rw [(Submodule.mem_bot ℂ).1 hx, map_zero]

/-- If the top summand of the whole is a line then so is that of the first piece. -/
theorem Laws.finrank_topEigenspace_left_le_one {a : FloerData A.orientation A.curve}
    (d' : OrientationData a) (h : finrank ℂ ↥(topEigenspace (d.muOfMap ζ) d.muPoint g) = 1) :
    finrank ℂ ↥(topEigenspace (d'.muOfMap θ) d'.muPoint g) ≤ 1 := by
  subst hg hθ hζ
  obtain ⟨a₂, ⟨d₂⟩⟩ := L.exists_data P
  obtain ⟨e, -, he, -⟩ := L.excision X d' d₂ d
  exact finrank_le_one_of_bijOn he h

include hη

/-- If the top summands of the pieces have dimension at most one then so has that of the whole. -/
theorem Laws.finrank_topEigenspace_le_one
    (h : ∀ {a : FloerData A.orientation A.curve} (d' : OrientationData a),
      finrank ℂ ↥(topEigenspace (d'.muOfMap θ) d'.muPoint g) ≤ 1)
    (h' : ∀ {p : FloerData P.orientation P.curve} (d' : OrientationData p),
      finrank ℂ ↥(topEigenspace (d'.muOfMap η) d'.muPoint g) ≤ 1) :
    finrank ℂ ↥(topEigenspace (d.muOfMap ζ) d.muPoint g) ≤ 1 := by
  subst hg hθ hη hζ
  obtain ⟨a₁, ⟨d₁⟩⟩ := L.exists_data A
  obtain ⟨a₂, ⟨d₂⟩⟩ := L.exists_data P
  obtain ⟨e, -, he, -⟩ := L.excision X d₁ d₂ d
  have := Marked.finiteDimensional_homology d₁
  have := Marked.finiteDimensional_homology d₂
  exact (finrank_le_of_bijOn he (h' d₂)).trans (h d₁)

end Excision

variable [T2Space N] [CompactSpace N]

/-- **The bound on the angle of a double.** -/
theorem Laws.exists_int_of_isWeight_double {H : IsFold 3 E r} [ConnectedSpace H.Double]
    {o' : Manifold.Orientation (𝓡 3) H.Double} {w' : Set H.Double}
    (h : IsOddSurface w' (fun y => -I * H.angle y) g) {K : (H.Double → ℂ) → ℂ}
    (hK : IsWeight H.Double o' w' K) : ∃ n : ℤ, K H.angle = n ∧ n ≤ 2 * g - 2 ∧ (n = 2 * g - 2 →
      ∃ (a : FloerData o' w') (d : OrientationData a),
        topEigenspace (d.muOfMap fun y => -I * H.angle y) d.muPoint g ≠ ⊥) := by
  have h1 := (hK.isAdditive L).apply_neg_I_mul ⟨H.contMDiff_angle, H.norm_angle⟩
  obtain ⟨-, _, _, a, d, x, hx0, hx2, hx⟩ := hK
  have h3 := hx _ h.toIsCircleMap
  obtain ⟨k, hk, hz⟩ := L.exists_eq_two_mul (A := h.marked o') h d
    ((Submodule.ne_bot_iff _).2 ⟨x, ⟨h3, hx2⟩, hx0⟩)
  have hk' := (abs_lt.1 hk).2
  refine ⟨2 * k, by rw [← h1, hz]; push_cast; rfl, by omega, fun hk => ⟨a, d,
    (Submodule.ne_bot_iff _).2 ⟨x, ⟨?_, hx2⟩, hx0⟩⟩⟩
  have h4 : (2 * k : ℂ) = 2 * ((g : ℤ) : ℂ) - 2 := by exact_mod_cast hk
  rw [hz, h4] at h3
  exact h3

variable [ConnectedSpace N]

/-- **The bound is taken for all curves that differ by a diffeomorphism** that keeps the class of
the surface. -/
theorem Laws.exists_isWeight_of_diffeomorph {f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hf : o.Preserves o f)
    {φ : N → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ) (hfE : ∀ x, E (f x) = E x * exp (φ x * I))
    (h : IsOddSurface (f ⁻¹' w) E g) {θ : N → ℂ} {g' : ℕ} (h' : IsOddSurface w θ g')
    {a : FloerData o (f ⁻¹' w)} (d : OrientationData a)
    (hd : topEigenspace (d.muOfMap E) d.muPoint g ≠ ⊥) :
    ∃ K, IsWeight N o w K ∧ K E = 2 * g - 2 := by
  obtain ⟨b, ⟨d'⟩⟩ : ∃ b : FloerData o w, Nonempty (OrientationData b) :=
    L.exists_data (h'.marked o)
  have hE : IsCircleMap E := h.toIsCircleMap
  obtain ⟨e, he⟩ := L.exists_equiv_of_preimage hE hf hφ hfE h h' d d' (2 * ((g : ℤ) : ℂ) - 2) 2
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hd
  exact L.exists_isWeight h' d' hE
    ((Submodule.ne_bot_iff _).2 ⟨e x, he x hx, e.map_ne_zero_iff.2 hx0⟩)

/-- **The bound is taken on lines for all curves that differ by a diffeomorphism** that keeps the
class of the surface, if it is for one. -/
theorem Laws.isLine_of_diffeomorph {f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hf : o.Preserves o f)
    {φ : N → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ) (hfE : ∀ x, E (f x) = E x * exp (φ x * I))
    (h : IsOddSurface (f ⁻¹' w) E g) (hl : ∀ {a : FloerData o (f ⁻¹' w)} (d : OrientationData a),
      finrank ℂ ↥(topEigenspace (d.muOfMap E) d.muPoint g) ≤ 1) : IsLine N o w E (2 * g - 2) := by
  have h1 : IsLine N o (f ⁻¹' w) E (2 * g - 2) := fun _ _ _ _ _ _ d => by
    rw [show ((2 * g - 2 : ℤ) : ℂ) = 2 * ((g : ℤ) : ℂ) - 2 by push_cast; rfl]
    exact hl d
  have h2 := h1.of_diffeomorph L h.toIsCircleMap hf.diffeomorph_symm (φ := fun x => -φ (f.symm x))
    (hφ.comp f.symm.contMDiff).neg (fun x => by
      rw [← f.apply_symm_apply x, hfE, f.symm_apply_apply, mul_assoc, ← exp_add, ofReal_neg,
        neg_mul, add_neg_cancel, exp_zero, mul_one]) h
  rwa [← preimage_comp, show f ∘ f.symm = id from funext f.apply_symm_apply, preimage_id] at h2

/-- **The bound on connected fibres.** -/
theorem IsWeight.isBounded {K : (N → ℂ) → ℂ} (h : IsWeight N o w K) (hE : IsConnectedFibre E)
    (hw : IsOdd w E) : IsBounded K E := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ :=
    exists_isCollar hE.contMDiff hE.norm_eq_one hE.mfderiv_ne_zero hE.isConnected
  obtain ⟨g, hg, -, hEg⟩ := hE.exists_genus hJ hρ o
  obtain ⟨α, hα⟩ := hw.exists_isOddSurface hE.toIsCircleMap hJ hρ hg
  have hadd := h.isAdditive L
  obtain ⟨-, _, _, a, d, x, hx0, hx2, hK⟩ := h
  obtain ⟨k, hk, hz⟩ := L.exists_eq_two_mul (A := hα.marked o) hα d
    ((Submodule.ne_bot_iff _).2 ⟨x, ⟨hK _ hα.toIsCircleMap, hx2⟩, hx0⟩)
  have h1 : K (fun y => exp (-α * I) * E y) = K E := by
    have h2 : IsCircleMap fun _ : N => exp ((-α : ℝ) * I) := .exp contMDiff_const
    rw [show (fun y => exp (-α * I) * E y) = fun y => exp ((-α : ℝ) * I) * E y by
      rw [ofReal_neg], hadd.mul h2 hE.toIsCircleMap, hadd.exp contMDiff_const, zero_add]
  refine ⟨2 * k, by rw [← h1, hz]; push_cast; rfl, ?_⟩
  rw [hEg]
  have := (abs_lt.1 hk).2
  omega

/-- **From the double to the manifold.**  The double of the complement of a fibre carries closed
curves of two copies of one curve and any curve in a certain level of the second copy, and if the
bound is taken on the double with such a curve then it is taken on the manifold.  If it is taken on
at most a line of the manifold, then so it is on the double, and if it is taken on a line of the
double, then on at most a line of the manifold. -/
theorem Laws.exists_double (hE : IsConnectedFibre E) (hw : IsOdd w E) (hJ : IsCollar E J ρ)
    (hρ : ρ < Real.pi) (o : Manifold.Orientation (𝓡 3) N) (H : IsFold 3 E r)
    [ConnectedSpace H.Double] (hr : Real.pi - ρ < r) (hg : Surface.IsOfType S g 0 0) :
    ∃ (o' : Manifold.Orientation (𝓡 3) H.Double) (Ψ : N ⊕ N ≃ H.Double) (v : Set N) (t₀ : ℝ),
      t₀ ∈ Ioo (-ρ) 0 ∧ {s | J (s, t₀) ∈ v}.Finite ∧
      (∀ s, H.proj (Ψ (.inr (J (s, t₀)))) = J (s, t₀) ∧
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => Ψ (.inr x)) (J (s, t₀))) ∧
      ∀ {β : Set N} {m : ℕ} {b : Fin m → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}, IsCircles β b → Disjoint v β →
        (β ⊆ range fun s => J (s, t₀)) →
        IsOddSurface (Ψ '' (Sum.inl '' v ∪ Sum.inr '' (v ∪ β))) (fun y => -I * H.angle y) g ∧
          ∀ {a : FloerData o' (Ψ '' (Sum.inl '' v ∪ Sum.inr '' (v ∪ β)))} (d : OrientationData a),
            (topEigenspace (d.muOfMap fun y => -I * H.angle y) d.muPoint g ≠ ⊥ →
              ∃ K, IsWeight N o w K ∧ K E = 2 * g - 2) ∧
            (DualityLaw → 0 < g → IsLine N o w E (2 * g - 2) →
              finrank ℂ ↥(topEigenspace (d.muOfMap fun y => -I * H.angle y) d.muPoint g) ≤ 1) ∧
            (finrank ℂ ↥(topEigenspace (d.muOfMap fun y => -I * H.angle y) d.muPoint g) = 1 →
              IsLine N o w E (2 * g - 2)) := by
  have hr0 := H.mem_Ioo
  obtain ⟨δ₁, h1, h2⟩ := exists_between (show Real.pi - r < ρ by linarith)
  obtain ⟨δ₂, h3, h4⟩ := exists_between h2
  have hδ₁ : 0 < δ₁ := by linarith [hr0.2]
  have hE' := hE.toIsCircleMap
  obtain ⟨α, hα⟩ := hw.exists_isOddSurface hE' hJ hρ hg
  obtain ⟨n, c, m, hc, hm, hodd⟩ := hw
  obtain ⟨f, J', F, hfo, hf, hJ', hF, hJw⟩ := exists_straight hc hJ hE' hρ o (hδ₁.trans h3) h4
  obtain ⟨φ, hφ, hfE⟩ := hf E hE'
  obtain ⟨c', hc'f, hc'⟩ := hc.exists_image (φ := f.symm) (fun x _ => f.symm.isLocalDiffeomorph x)
    f.symm.injective.injOn
  rw [show f.symm '' w = f ⁻¹' w from f.toEquiv.symm.image_eq_preimage_symm w] at hc'
  have hJw' : ∀ t, |t| < δ₁ → ∀ s, J' (s, t) ∈ f ⁻¹' w ↔ s ∈ F := fun t ht => hJw t (by linarith)
  have hFodd : Odd F.ncard := by
    obtain ⟨h5, h6⟩ := hc'.isTransverseCurve_of_isCollar hE' hJ' hF hδ₁ hJw'
    refine h6 ▸ (hc'.odd_ncard_iff hE' h5 fun k => ?_).2 hodd
    obtain ⟨θ, hθ, hθ1, hθc⟩ := hm k
    refine ⟨fun t => θ t - φ (c' k (Circle.exp (2 * Real.pi * t))) / (2 * Real.pi), ?_, fun t => ?_,
      fun t => ?_⟩
    · have h7 := (hφ.continuous.comp (c' k).contMDiff.continuous).comp
        (Circle.exp.continuous.comp (continuous_const.mul continuous_id) :
          Continuous fun t : ℝ => Circle.exp (2 * Real.pi * t))
      exact hθ.sub (h7.div_const _)
    · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, hθ1]
      ring
    · have h7 := hfE (c' k (Circle.exp (2 * Real.pi * t)))
      rw [hc'f, f.apply_symm_apply, hθc, ← hc'f, ← div_eq_iff (exp_ne_zero _), ← exp_sub] at h7
      rw [← h7]
      push_cast
      field_simp
  obtain ⟨o', Ψ, hproj, hΨ, h5⟩ := exists_excision_double hc' hE' hJ' hρ o H h1 h2 hg hF hFodd hJw'
  obtain ⟨t₀, ht₀, ht₀'⟩ : ∃ t₀ : ℝ, t₀ ∈ Ioo (-δ₂) 0 ∧ δ₁ ≤ |t₀| :=
    ⟨-((δ₁ + δ₂) / 2), ⟨by linarith, by linarith⟩, le_abs.2 (.inr (by linarith))⟩
  have ht₁ : t₀ ∈ Ioo (-ρ) ρ := ⟨by linarith [ht₀.1], by linarith [ht₀.2, hJ.pos]⟩
  have hJt : ∀ s, arg (E (J (s, t₀))) = t₀ := fun s => hJ.arg_apply hρ.le s ht₁
  refine ⟨o', Ψ, f ⁻¹' w, t₀, ⟨ht₁.1, ht₀.2⟩, ?_, fun s =>
    ⟨(hproj _ ((hJt s).symm ▸ ht₀')).2, hΨ _ fun h => ?_⟩, fun {β m b} hb hβ hβJ => ?_⟩
  · have hi : Injective fun s => J (s, t₀) := fun s s' h =>
      congrArg Prod.fst (hJ.injOn ⟨mem_univ _, ht₁⟩ ⟨mem_univ _, ht₁⟩ h)
    refine ((hF.image fun s => J' (s, t₀)).preimage hi.injOn).subset fun s hs => ?_
    obtain ⟨s', hs'⟩ := hJ'.exists_eq (J (s, t₀)) (by rw [hJt]; exact abs_lt.2 ht₁)
    rw [hJt] at hs'
    exact ⟨s', (hJw t₀ (abs_le.2 ⟨ht₀.1.le, by linarith [ht₀.2]⟩) s').1 (hs' ▸ hs), hs'⟩
  · have h6 := hJt s
    rw [h, arg_one] at h6
    exact ht₀.2.ne' h6
  · obtain ⟨h₁, h₂, h, X, hXg, hXl, hXr, hXd⟩ := h5 hb hβ fun y hy => by
      obtain ⟨s, rfl⟩ := hβJ hy
      exact (hJt s).symm ▸ ht₀'
    refine ⟨h, fun {a} d => ⟨fun hd => ?_, fun D hg0 hl => ?_, fun hd => ?_⟩⟩
    · obtain ⟨a', d', hd'⟩ := L.exists_topEigenspace_ne_bot X (b := a) d hXg hXl hXd hd
      exact L.exists_isWeight_of_diffeomorph hfo hφ hfE h₁ hα (a := a') d' hd'
    · have h7 {a' : FloerData o (f ⁻¹' w)} (d' : OrientationData a') :
          finrank ℂ ↥(topEigenspace (d'.muOfMap E) d'.muPoint g) ≤ 1 := by
        have h8 := hl.of_diffeomorph L hE' hfo hφ hfE hα E g h₁ d'
        rw [show ((2 * g - 2 : ℤ) : ℂ) = 2 * ((g : ℤ) : ℂ) - 2 by push_cast; rfl] at h8
        exact h8
      have h8 : β ⊆ range fun s => J' (s, t₀) := fun y hy => by
        obtain ⟨s, rfl⟩ := hβJ hy
        obtain ⟨s', hs'⟩ := hJ'.exists_eq (J (s, t₀)) (by rw [hJt]; exact abs_lt.2 ht₁)
        exact ⟨s', by rwa [hJt] at hs'⟩
      obtain ⟨a₀, ⟨d₀⟩⟩ : ∃ a₀ : FloerData o (f ⁻¹' w), Nonempty (OrientationData a₀) :=
        L.exists_data (h₁.marked o)
      exact L.finrank_topEigenspace_le_one X (b := a) d hXg hXl hXr hXd h7 fun d' =>
        (L.finrank_topEigenspace_conj_union_le D hE' hJ' hρ hg hg0 hc' hF hFodd h4.le
          (fun t ht => hJw t ht.le) hb hβ ht₀ h8 d₀ d').trans (h7 d₀)
    · exact L.isLine_of_diffeomorph hfo hφ hfE h₁ fun {a'} d' =>
        L.finrank_topEigenspace_left_le_one X (b := a) d hXg hXl hXd (a := a') d' hd

/-- **The bound is taken for surface bundles,** on a line. -/
theorem Laws.exists_isWeight_of_mfderiv_ne_zero (o : Manifold.Orientation (𝓡 3) N)
    (hE : IsConnectedFibre E) (hw : IsOdd w E) (h0 : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) :
    (∃ K, IsWeight N o w K ∧ K E = complexity E) ∧ IsLine N o w E (complexity E) := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ :=
    exists_isCollar hE.contMDiff hE.norm_eq_one hE.mfderiv_ne_zero hE.isConnected
  obtain ⟨g, hg, hg2, hEg⟩ := hE.exists_genus hJ hρ o
  let r := Real.pi - ρ / 2
  have H : IsFold 3 E r := ⟨hE.contMDiff, hE.norm_eq_one, ⟨by simp only [r]; linarith [Real.pi_pos],
    by simp only [r]; linarith [hJ.pos]⟩, fun x _ => h0 x⟩
  have hP := isProduct_double hJ H h0
  have : ConnectedSpace H.Double := by
    obtain ⟨f, hf, -, hf1, -⟩ := hP
    exact (surjOn_univ.1 (hf1.surjOn.mono (subset_univ _) subset_rfl)).connectedSpace
      hf.contMDiff.continuous
  obtain ⟨o', Ψ, v, t₀, -, -, -, h1⟩ := L.exists_double hE hw hJ hρ o H
    (by simp only [r]; linarith [hJ.pos]) hg
  obtain ⟨h2, h3⟩ := h1 (β := ∅) (b := Fin.elim0) ⟨fun k => k.elim0, fun k => k.elim0, by simp,
    fun k => k.elim0⟩ (disjoint_empty v) (empty_subset _)
  obtain ⟨a, ⟨d⟩⟩ := L.exists_data (h2.marked o')
  have h4 := L.finrank_topEigenspace (A := h2.marked o') (by omega : 0 < g) h2 hP d
  obtain ⟨h5, -, h6⟩ := h3 (a := a) d
  obtain ⟨K, hK, hKE⟩ := h5 (ne_bot_of_finrank_eq_one h4)
  exact ⟨⟨K, hK, by rw [hKE, hEg]; push_cast; rfl⟩, hEg ▸ h6 h4⟩

/-- **The bound on the double of the complement of a fibre.**  For a curve that is odd on a given
surface the bound is taken on the double only if it is taken on the manifold, and on a line if it is
taken on a line of the manifold. -/
theorem Laws.exists_curve_double (o : Manifold.Orientation (𝓡 3) N)
    (hE : IsConnectedFibre E) (hw : IsOdd w E) (hJ₀ : IsCollar E J ρ) (H : IsFold 3 E r)
    (hr₀ : Real.pi - ρ < r) [ConnectedSpace H.Double] {γ b : S → ℂ} (hγ : IsCrossing γ b)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) {G : H.Double → ℂ} (k : ℕ)
    (hG : IsConnectedFibre G) (hGJ : ∀ y s, ∀ t ∈ Ioo (-ρ) 0, H.proj y = J (s, t) →
      G y = γ s * H.angle y ^ (2 * k + 1)) :
    ∃ (o' : Manifold.Orientation (𝓡 3) H.Double) (w' : Set H.Double), IsOdd w' G ∧
      (∀ K, IsWeight H.Double o' w' K → ∃ n : ℤ, K H.angle = n ∧ n ≤ complexity E ∧
        (n = complexity E → ∃ K', IsWeight N o w K' ∧ K' E = complexity E)) ∧
      (DualityLaw → IsLine N o w E (complexity E) →
        IsLine H.Double o' w' H.angle (complexity E)) := by
  have hr2 := H.mem_Ioo
  let ρ' := min ρ (Real.pi - r / 2)
  have hρ : ρ' < Real.pi := (min_le_right _ _).trans_lt (by linarith [hr2.1])
  have hρρ : ρ' ≤ ρ := min_le_left _ _
  have hr : Real.pi - ρ' < r := by
    rcases min_choice ρ (Real.pi - r / 2) with h | h <;> simp only [ρ', h] <;> linarith [hr2.1]
  have hJ : IsCollar E J ρ' := hJ₀.mono (lt_min hJ₀.pos (by linarith [hr2.2, hr2.1])) hρρ
  obtain ⟨g, hg, hg2, hEg⟩ := hE.exists_genus hJ hρ o
  obtain ⟨o', Ψ, v, t₀, ht₀, hv, hΨ, h1⟩ := L.exists_double hE hw hJ hρ o H hr hg
  have h0 : IsCircles (∅ : Set N) (Fin.elim0 : Fin 0 → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯) :=
    ⟨fun k => k.elim0, fun k => k.elim0, by simp, fun k => k.elim0⟩
  obtain ⟨n, c, hc1, hc2, hc3, hc4⟩ :=
    (h1 h0 (disjoint_empty v) (empty_subset _)).1.isTransverseCurve
  rw [union_empty] at hc3
  obtain ⟨β, m, b', hβ, hvβ, hβJ, hodd⟩ := exists_isOdd_double hJ hρ ht₀ hv hΨ
    ⟨hc1, hc2, hc3, fun k t => (hc4 k t).1⟩ hγ hb hb1 hG.toIsCircleMap
    fun y s t ht => hGJ y s t ⟨(neg_le_neg hρρ).trans_lt ht.1, ht.2⟩
  obtain ⟨h2, h3⟩ := h1 hβ hvβ hβJ
  refine ⟨o', _, hodd, fun K hK => ?_, fun D hl θ g' hθ _ _ a d => ?_⟩
  · obtain ⟨n, hn, hle, htop⟩ := L.exists_int_of_isWeight_double h2 hK
    refine ⟨n, hn, hEg ▸ hle, fun h => ?_⟩
    obtain ⟨a, d, hd⟩ := htop (h.trans hEg)
    obtain ⟨K', hK', hKE⟩ := (h3 d).1 hd
    exact ⟨K', hK', by rw [hKE, hEg]; push_cast; rfl⟩
  · have h4 := (h3 d).2.1 D (by omega) (hEg ▸ hl)
    have hadd : IsAdditive d.muOfMap := L.isAdditive_mu (A := h2.marked o') d
    rw [hadd.apply_neg_I_mul ⟨H.contMDiff_angle, H.norm_angle⟩, topEigenspace,
      show 2 * ((g : ℤ) : ℂ) - 2 = (complexity E : ℂ) by rw [hEg]; push_cast; rfl] at h4
    exact h4

/-- **Instanton homology measures surfaces.** -/
theorem Laws.isSurfaceTheory : IsSurfaceTheory IsWeight fun _ _ _ => IsOdd where
  isAdditive h := h.isAdditive L
  odd_of_mul hE hF hf h := h.of_mul hE hF hf
  isBounded h hE hw := h.isBounded L hE hw
  of_mfderiv_ne_zero o _ _ hE hw h0 := (L.exists_isWeight_of_mfderiv_ne_zero o hE hw h0).1
  of_double := by
    intro N _ _ _ _ _ _ o w E hE hw S _ _ _ _ _ _ J ρ hJ r H hr _ γ b hγ hb hb1 G k hG hGJ
    obtain ⟨o', w', h1, h2, -⟩ := L.exists_curve_double o hE hw hJ H hr hγ hb hb1 k hG hGJ
    exact ⟨o', w', h1, h2⟩

end FurtherProofs.InstantonKnot

end
