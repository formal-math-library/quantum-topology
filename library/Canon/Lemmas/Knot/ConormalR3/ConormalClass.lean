/-
The objects with micro-support in the conormal of a knot are a stratified class.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.ConormalR3.MicroConormal
import Canon.Lemmas.Knot.ConormalR3.MicroConstant
import Canon.Lemmas.Knot.ConormalR3.SliceSupport
import Canon.Lemmas.Knot.ConormalR3.TimeSlice
import Canon.Lemmas.MicrolocalSheaf.Transform.ModelEquivalence

/-!
# Objects with micro-support in the conormal of a knot

The bounded objects on three-space whose micro-support lies in the conormal of a knot and the zero
section have locally constant cohomology off the knot, and every bounded object of this kind that
vanishes along the knot, or is constant along it, is one of them.

## Main result

* `KnotContact.isStratifiedClass_microClass`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology Opposite Set Pretriangulated
open TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

section Stalks

variable {X : TopCat.{u}}

omit [HasDerivedCategory.{w'} (ModuleCat.{u} k)] in
/-- The third object of a distinguished triangle has bounded stalks when the other two have. -/
theorem HasBoundedStalks.obj₃ {T : Triangle (SheafDerived k X)} (hT : T ∈ distTriang _)
    (h₁ : HasBoundedStalks T.obj₁) (h₂ : HasBoundedStalks T.obj₂) : HasBoundedStalks T.obj₃ := by
  obtain ⟨a₁, b₁, h₁⟩ := h₁.shift 1
  obtain ⟨a₂, b₂, h₂⟩ := h₂
  refine ⟨min a₁ a₂, max b₁ b₂, fun y i hi => ?_⟩
  have he := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).1
    ((DerivedCategory.homologyFunctor _ i).map_distinguished_exact _ (rot_of_distTriang T hT)) y
  exact he.isZero_of_both_zeros ((h₂ y i (by omega)).eq_of_src _ _)
    ((h₁ y i (by omega)).eq_of_tgt _ _)

omit [HasDerivedCategory.{w'} (ModuleCat.{u} k)] in
/-- A sheaf placed in degree zero has bounded stalks. -/
theorem hasBoundedStalks_single (A : TopCat.Sheaf (ModuleCat.{u} k) X) :
    HasBoundedStalks ((DerivedCategory.singleFunctor _ 0).obj A : SheafDerived k X) :=
  ⟨0, 0, fun y i hi => (moduleStalk k y).map_isZero (by
    rcases hi with h | h
    · exact DerivedCategory.isZero_of_isGE _ 0 i h
    · exact DerivedCategory.isZero_of_isLE _ 0 i h)⟩

/-- A morphism of sheaves that is bijective on a stalk is invertible on the derived stalk. -/
theorem isIso_derivedStalk_single {A B : TopCat.Sheaf (ModuleCat.{u} k) X} (ε : A ⟶ B) (x : X)
    (h : Function.Bijective ((moduleStalk k x).map ε)) :
    IsIso ((derivedStalk k x).map ((DerivedCategory.singleFunctor _ 0).map ε)) := by
  have := (ConcreteCategory.isIso_iff_bijective ((moduleStalk k x).map ε)).2 h
  exact (NatIso.isIso_map_iff ((moduleStalk k x).mapDerivedCategorySingleFunctor 0) ε).2
    (Functor.map_isIso (DerivedCategory.singleFunctor _ 0) _)

end Stalks

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) 1 M]

/-- Over an open set where a morphism is invertible the micro-supports of its source and target
agree. -/
theorem mem_microSupport_of_isIso {A B : SheafDerived k (TopCat.of M)} (ε : A ⟶ B) (U : Opens M)
    (h : ∀ x ∈ U, IsIso ((derivedStalk k (X := TopCat.of M) x).map ε))
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ microSupport 𝓘(ℝ, E) A)
    (hU : q.proj ∈ U) : q ∈ microSupport 𝓘(ℝ, E) B := by
  let j : TopCat.of U ⟶ TopCat.of M := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsSmoothOpenEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) j := .subtypeVal U
  have : IsIso ((derivedPullback k j).map ε) :=
    (isIso_derivedPullback_map_iff (j := j) ε).2 fun x => h x x.2
  have h₀ := microSupport_congr (I := 𝓘(ℝ, E)) (asIso ((derivedPullback k j).map ε))
  rw [hj.microSupport_derivedPullback, hj.microSupport_derivedPullback] at h₀
  have h₁ : (⟨⟨q.proj, hU⟩, (q.2 : E →L[ℝ] ℝ).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) j ⟨q.proj, hU⟩)⟩ :
      Manifold.CotangentBundle 𝓘(ℝ, E) U) ∈
        restrictCovectors 𝓘(ℝ, E) 𝓘(ℝ, E) j (microSupport 𝓘(ℝ, E) A) := ⟨q, hq, rfl, rfl⟩
  rw [h₀] at h₁
  obtain ⟨q', hq', h₂, h₃⟩ := h₁
  rwa [hj.eq_of_restrict (x := ⟨q.proj, hU⟩) rfl h₂ h₃]

end Manifold

end MicrolocalSheaf

namespace KnotContact

open MicrolocalSheaf

variable {k : Type} [Ring k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{0} k)]

omit [HasDerivedCategory.{w'} (ModuleCat.{0} k)] in
/-- Off the knot the objects with micro-support in its conormal have micro-support in the zero
section. -/
theorem eq_zero_of_mem_microSupport (K : SpaceKnot) {F : SheafDerived k (TopCat.of Space)}
    (hF : microClass 𝓘(ℝ, Space) (conormalCovectors K) F) :
    ∀ q ∈ microSupport 𝓘(ℝ, Space) F, q.proj ∉ K.carrier → q.2 = 0 := by
  intro q hq hqK
  refine (hF.2 hq).resolve_left fun ⟨_, s, hs, _⟩ => hqK ?_
  rw [K.carrier_eq_range, ← hs]
  exact mem_range_self s

/-- A bounded object that vanishes along the knot, with micro-support off the knot in the zero
section, has its micro-support in the conormal of the knot. -/
theorem microClass_of_hasStalksIn (K : SpaceKnot) {F : SheafDerived k (TopCat.of Space)}
    (hF : HasStalksIn K.carrierᶜ F) (hb : HasBoundedStalks F)
    (h : ∀ q ∈ microSupport 𝓘(ℝ, Space) F, q.proj ∉ K.carrier → q.2 = 0) :
    microClass 𝓘(ℝ, Space) (conormalCovectors K) F :=
  ⟨hb, fun q hq => (em (q.2 = 0)).elim Or.inr fun h0 => Or.inl
    ⟨h0, (mem_conormal_of_hasStalksIn K hF hb h q hq).resolve_left h0⟩⟩

/-- **The objects with micro-support in the conormal of a knot are a class stratified by the
knot.** -/
theorem isStratifiedClass_microClass (K : SpaceKnot) :
    IsStratifiedClass (M := TopCat.of Space) K.carrier
      (microClass (k := k) 𝓘(ℝ, Space) (conormalCovectors K)) where
  isClosedUnderIsomorphisms := inferInstance
  isLocallyConstantOn F hF i := isLocallyConstantOn_homology hF.1
    K.isClosed_carrier.isOpen_compl (eq_zero_of_mem_microSupport K hF) i
  cone T hT h₁ h₂ := ⟨h₁.1.obj₃ hT h₂.1, fun q hq =>
    (microSupport_obj₂_subset (rot_of_distTriang T hT) hq).elim (fun h => h₂.2 h)
      fun h => h₁.2 ((microSupport_shift (I := 𝓘(ℝ, Space)) 1).subset h)⟩
  restrict {E F} ε hF hE hε := by
    obtain ⟨a, b, hab⟩ := hF.1
    refine microClass_of_hasStalksIn K hE ⟨a, b, fun x i hi => ?_⟩ fun q hq hqK =>
      eq_zero_of_mem_microSupport K hF q (mem_microSupport_of_isIso ε
        ⟨K.carrierᶜ, K.isClosed_carrier.isOpen_compl⟩ hε hq hqK) hqK
    let h := (moduleStalk k (X := TopCat.of Space) x).mapDerivedHomologyIso i
    refine IsZero.of_iso ?_ (h.app E).symm
    by_cases hx : x ∈ K.carrier
    · exact (DerivedCategory.homologyFunctor (ModuleCat.{0} k) i).map_isZero
        (hE x (not_not.2 hx))
    · have := hε x hx
      exact (hab x i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso
        (asIso ((derivedStalk k (X := TopCat.of Space) x).map ε)) ≪≫ h.app F)
  extend A hA h0 := microClass_of_hasStalksIn K (fun x hx =>
    (Functor.map_isZero (DerivedCategory.singleFunctor _ 0) (h0 x (not_not.1 hx))).of_iso
      (((moduleStalk k (X := TopCat.of Space) x).mapDerivedCategorySingleFunctor 0).app A))
    (hasBoundedStalks_single A) (eq_zero_of_isLocallyConstantOn hA)
  cap {A} ε hA hε := by
    obtain ⟨D, g, δ, hT⟩ := distinguished_cocone_triangle
      ((DerivedCategory.singleFunctor _ 0).map ε)
    have hc := microSupport_constant_subset k (E := Space) (M := Space) (ModuleCat.of k k)
    have hD : microClass 𝓘(ℝ, Space) (conormalCovectors K) D :=
      microClass_of_hasStalksIn K (fun x hx => (isZero_derivedStalk_obj₃_iff hT x).2
          (isIso_derivedStalk_single ε x (hε x (not_not.1 hx))))
        (.obj₃ hT (hasBoundedStalks_single _) (hasBoundedStalks_single _)) fun q hq hqK =>
          (microSupport_obj₂_subset (rot_of_distTriang _ hT) hq).elim (fun h => hc h) fun h =>
            eq_zero_of_isLocallyConstantOn hA q ((microSupport_shift (I := 𝓘(ℝ, Space)) 1).subset h)
              hqK
    exact ⟨hasBoundedStalks_single A, fun q hq =>
      (microSupport_obj₂_subset (inv_rot_of_distTriang _ hT) hq).elim
        (fun h => hD.2 ((microSupport_shift (I := 𝓘(ℝ, Space)) (-1)).subset h))
          fun h => Or.inr (hc h)⟩

end KnotContact

end
