import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.VanishingFunctions
import Canon.Lemmas.GeometricCanonicalBasis.Lattice.FramesLattice
import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# The reduction of the lattice of congruent frames

Let `F` be a sheaf of `ℚ̄_ℓ`-modules with local bases that differ by matrices congruent to the unit
matrix and `ϖ` a uniformizer. The coordinates of an integral section of `F` modulo `ϖ` do not depend
on the basis. So the reduction modulo `ϖ` of the lattice of the integral sections is a constant
sheaf.

## Main results

* `CongruentFrames.reduction`: the coordinates modulo `ϖ`.
* `CongruentFrames.isReduction_reduction`: the reduction of the lattice is a constant sheaf.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {F : AdicSheaf ℓ X}
  {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)} {ϖ : integerRing ℓ E}
  (hϖ : ∀ x ∈ E, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ.1‖) (hϖ₀ : ϖ ≠ 0)

include hϖ hϖ₀

/-- The multiples of the uniformizer are the elements with norm less than `1`. -/
theorem mem_span_uniformizer {x : integerRing ℓ E} : x ∈ Ideal.span {ϖ} ↔ ‖x.1‖ < 1 := by
  rw [Ideal.mem_span_singleton, hϖ x.1 x.2.1]
  refine ⟨?_, dvd_integerRing hϖ₀⟩
  rintro ⟨y, rfl⟩
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) y.2.2)

/-- The residue field of a finite extension of `ℚ_ℓ` is discrete. -/
theorem discreteTopology_quotient_uniformizer :
    DiscreteTopology (integerRing ℓ E ⧸ Ideal.span {ϖ}) := by
  refine QuotientAddGroup.discreteTopology ?_
  convert isOpen_lt (continuous_subtype_val (p := (· ∈ integerRing ℓ E))).norm continuous_const
  exact Set.ext fun x ↦ mem_span_uniformizer hϖ hϖ₀

variable {I : Type} [Fintype I] [DecidableEq I] {Φ : CongruentFrames E F I} {U V : X.ProEt}

omit hϖ hϖ₀ in
/-- The coordinates of an integral section with respect to a frame. -/
noncomputable def CongruentFrames.integralValue (s : Φ.integralSections U) (g : V ⟶ U)
    {e : I → F.val.obj (op V)} (he : e ∈ Φ.frames V) (v : V.left) : I → integerRing ℓ E :=
  fun i ↦ ⟨_, s.2 g he v i⟩

/-- The classes modulo the uniformizer of the coordinates of an integral section are a continuous
function. -/
theorem CongruentFrames.exists_residue (s : Φ.integralSections U) :
    ∃ r : C(U.left, I → integerRing ℓ E ⧸ Ideal.span {ϖ}), ∀ ⦃V : X.ProEt⦄ (g : V ⟶ U)
      ⦃e : I → F.val.obj (op V)⦄ (he : e ∈ Φ.frames V) (v : V.left),
        r (g.left v) = fun i ↦ Ideal.Quotient.mk _ (integralValue s g he v i) := by
  choose V g e v he hv using Φ.exists_frame (U := U)
  let r (x : U.left) : I → integerRing ℓ E ⧸ Ideal.span {ϖ} :=
    fun i ↦ Ideal.Quotient.mk _ (integralValue s (g x) (he x) (v x) i)
  have hr ⦃V' : X.ProEt⦄ (g' : V' ⟶ U) ⦃e' : I → F.val.obj (op V')⦄ (he' : e' ∈ Φ.frames V')
      (v' : V'.left) :
      r (g'.left v') = fun i ↦ Ideal.Quotient.mk _ (integralValue s g' he' v' i) := by
    obtain ⟨M, hM, h⟩ := Φ.exists_isCongruent (he (g'.left v')) he' (hv (g'.left v'))
    obtain ⟨w, hw, hw'⟩ := hM.vecMul_sub_mem (integralValue s (g _) (he (g'.left v')) (v _))
    refine funext fun i ↦ (Ideal.Quotient.eq.2 ((mem_span_uniformizer hϖ hϖ₀).2 ?_)).symm
    have h₁ : integralValue s g' he' v' i = w i := Subtype.ext ((congrFun (h s) i).trans (hw' i))
    rw [h₁]
    exact hw i
  obtain ⟨S, hS, h⟩ := Φ.exists_mem U
  refine ⟨⟨r, continuous_of_mem_topology hS fun V' g' hg ↦ ?_⟩, hr⟩
  obtain ⟨e', he'⟩ := h g' hg
  rw [show r ∘ g'.left = _ from funext (hr g' he')]
  exact continuous_pi fun i ↦ continuous_quotient_mk'.comp
    ((continuous_coefficientValue _).subtype_mk _)

/-- The classes modulo the uniformizer of the coordinates of an integral section. -/
noncomputable def CongruentFrames.residue (s : Φ.integralSections U) :
    C(U.left, I → integerRing ℓ E ⧸ Ideal.span {ϖ}) :=
  (exists_residue hϖ hϖ₀ s).choose

/-- The class modulo the uniformizer at the image of a point of an object with a frame. -/
theorem CongruentFrames.residue_apply (s : Φ.integralSections U) (g : V ⟶ U)
    {e : I → F.val.obj (op V)} (he : e ∈ Φ.frames V) (v : V.left) (i : I) :
    residue hϖ hϖ₀ s (g.left v) i = Ideal.Quotient.mk _ (integralValue s g he v i) :=
  congrFun ((exists_residue hϖ hϖ₀ s).choose_spec g he v) i

omit hϖ hϖ₀ in
/-- Two functions on an object are equal if they are equal on all objects with frames. -/
theorem CongruentFrames.ext_frames {M : Type*} [TopologicalSpace M] (Φ : CongruentFrames E F I)
    {r r' : C(U.left, M)} (h : ∀ ⦃V : X.ProEt⦄ (g : V ⟶ U) ⦃e : I → F.val.obj (op V)⦄
      (_ : e ∈ Φ.frames V) (v : V.left), r (g.left v) = r' (g.left v)) : r = r' :=
  ContinuousMap.ext fun x ↦ by
    obtain ⟨V, g, e, v, he, rfl⟩ := Φ.exists_frame x
    exact h g he v

variable (Φ) in
/-- The classes modulo the uniformizer, as a homomorphism to the sections of the constant sheaf. -/
noncomputable def CongruentFrames.reduction (U : X.ProEt) : Φ.integralSections U →+
    (vanishingSheaf (∅ : Set X) (I → integerRing ℓ E ⧸ Ideal.span {ϖ})).obj.obj (op U) :=
  AddMonoidHom.mk' (fun s ↦ ⟨⟨residue hϖ hϖ₀ s, fun _ hx ↦ hx.elim⟩⟩) fun s t ↦
    congrArg ULift.up (Subtype.ext (Φ.ext_frames fun V g e he v ↦ funext fun i ↦ by
      refine (residue_apply hϖ hϖ₀ _ g he v i).trans (Eq.trans ?_ (congrArg₂ (· + ·)
        (residue_apply hϖ hϖ₀ s g he v i) (residue_apply hϖ hϖ₀ t g he v i)).symm)
      refine (congrArg _ (Subtype.ext ?_)).trans (map_add (Ideal.Quotient.mk _) _ _)
      exact (congrFun ((congrArg _ (map_add (restrictHom F g) s.1 t.1)).trans
        ((Φ.isLocalBasis he).value_add (𝟙 V) v _ _)) i)))

/-- The reduction modulo the uniformizer of the lattice of the integral sections is a constant
sheaf. -/
theorem CongruentFrames.isReduction_reduction [FiniteDimensional ℚ_[ℓ] E] :
    (Φ.lattice hϖ).IsReduction (Φ.reduction hϖ hϖ₀) where
  naturality {U V} f s := congrArg ULift.up (Subtype.ext (Φ.ext_frames fun W g e he w ↦
    funext fun i ↦ by
      refine (residue_apply hϖ hϖ₀ _ g he w i).trans (Eq.trans (congrArg _ (Subtype.ext ?_))
        (residue_apply hϖ hϖ₀ s (g ≫ f) he w i).symm)
      exact congrArg (fun t ↦ (Φ.isLocalBasis he).value (𝟙 W) w t i)
        (restrictHom_restrictHom F g f s.1)))
  eq_zero_iff {U} s := by
    have hϖ₁ : ϖ.1 ≠ 0 := fun h ↦ hϖ₀ (Subtype.ext h)
    refine ⟨fun h ↦ ⟨coefficientConst U ϖ.1⁻¹ • s.1, fun V g e he v i ↦ ?_, ?_⟩, ?_⟩
    · have h₁ : residue hϖ hϖ₀ s = 0 := congrArg (fun z ↦ z.down.1) h
      have h₂ := (residue_apply hϖ hϖ₀ s g he v i).symm.trans (congrArg (fun r ↦ r (g.left v) i) h₁)
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h₂)
      rw [restrictHom_smul, IsLocalBasis.value_smul]
      refine Set.mem_of_eq_of_mem ?_ y.2
      refine (congrArg (fun z : integerRing ℓ E ↦ ϖ.1⁻¹ * z.1) hy).trans ?_
      exact inv_mul_cancel_left₀ hϖ₁ y.1
    · have h₁ : coefficientConst U ϖ.1 * coefficientConst U ϖ.1⁻¹ = 1 :=
        (map_mul (constantSection ℓ (op U)) _ _).symm.trans
          ((congrArg _ (mul_inv_cancel₀ hϖ₁)).trans (map_one _))
      exact ((one_smul _ s.1).symm.trans (congrArg (· • s.1) h₁.symm)).trans (mul_smul _ _ _)
    · rintro ⟨t, ht, hst⟩
      refine congrArg ULift.up (Subtype.ext (Φ.ext_frames fun V g e he v ↦ funext fun i ↦ ?_))
      refine (residue_apply hϖ hϖ₀ s g he v i).trans (Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_span_singleton.2 ⟨integralValue ⟨t, ht⟩ g he v i, Subtype.ext ?_⟩))
      refine (congrArg (fun t ↦ (Φ.isLocalBasis he).value (𝟙 V) v t i)
        ((congrArg _ hst).trans (restrictHom_smul F g (coefficientConst U ϖ.1) t))).trans ?_
      exact congrFun ((Φ.isLocalBasis he).value_smul (𝟙 V) v _ _) i
  exists_eq {U} f := by
    obtain ⟨S, hS, h⟩ := Φ.exists_mem U
    refine ⟨S, hS, fun V g hg ↦ ?_⟩
    obtain ⟨e, he⟩ := h g hg
    have := discreteTopology_quotient_uniformizer hϖ hϖ₀
    let f' : C(V.left, I → integerRing ℓ E ⧸ Ideal.span {ϖ}) := f.down.1.comp g.left.base.hom
    let σ : integerRing ℓ E ⧸ Ideal.span {ϖ} → integerRing ℓ E := Quotient.out
    let a (i : I) : C(V.left, PadicAlgCl ℓ) := ⟨fun v ↦ (σ (f' v i)).1,
      (continuous_of_discreteTopology (f := fun z ↦ (σ z).1)).comp
        ((continuous_apply i).comp f'.continuous)⟩
    have ha (i : I) (v) : a i v ∈ integerRing ℓ E := (σ (f' v i)).2
    refine ⟨⟨∑ i, integralSection E (a i) (ha i) • e i,
      sum_mem fun i _ ↦ smul_mem (ha i) (frame_mem he i)⟩, ?_⟩
    refine congrArg ULift.up (Subtype.ext (ContinuousMap.ext fun v ↦ funext fun i ↦ ?_))
    refine (residue_apply hϖ hϖ₀ _ (𝟙 V) he v i).trans
      (Eq.trans (congrArg _ (Subtype.ext ?_)) (Ideal.Quotient.mk_out (f' v i)))
    have h₁ := (Φ.isLocalBasis he).value_sum_basis (𝟙 V) v fun i ↦ integralSection E (a i) (ha i)
    simp only [restrictHom_id] at h₁
    exact (congrArg (fun t ↦ (Φ.isLocalBasis he).value (𝟙 V) v t i) (restrictHom_id F _)).trans
      (congrFun h₁ i)

end ComparisonTheorems.GeometricCanonicalBasis
