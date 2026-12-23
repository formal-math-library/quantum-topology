import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.RankLocus
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilySection
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.GluedPoints
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.SectionAlgebra

/-!
# The space of sections of the bundle of orbit closures of a family

The sections of the bundle of orbit closures over the base changes of a family of torsors on a
two-chart curve are represented by an algebra of finite presentation over the parameters, and the
parameters at which a section consists of orbit points form an open set.

## Main results

* `LanglandsSpectral.OrbitChart.exists_universal_familySection`: the universal section.
* `LanglandsSpectral.OrbitChart.exists_pointLocus`: finitely many parameters cutting out the orbit
  points.
-/

noncomputable section

universe u

open TensorProduct RightComodule HopfAlgebra
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral.OrbitChart

/-- Two points of an algebra over the same map of bases that agree on generators are equal. -/
theorem algHom_ext_over {k B B' E : Type u} [CommSemiring k] [CommSemiring B] [Algebra k B]
    [CommSemiring B'] [Algebra k B'] [Semiring E] [Algebra k E] [Algebra B E] {χ : B →ₐ[k] B'}
    {s : Set E} (hs : Algebra.adjoin B s = ⊤) {f g : E →ₐ[k] B'}
    (hf : ∀ b, f (algebraMap B E b) = χ b) (hg : ∀ b, g (algebraMap B E b) = χ b)
    (h : ∀ x ∈ s, f x = g x) : f = g := by
  let _ : Algebra B B' := χ.toRingHom.toAlgebra
  refine AlgHom.ext fun x ↦ DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top hs
    (φ₁ := ({ f.toRingHom with commutes' := hf } : E →ₐ[B] B'))
    (φ₂ := ({ g.toRingHom with commutes' := hg } : E →ₐ[B] B')) h) x

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {O : OrbitChart π}

section Eval

variable {B B' B₁ B₁' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [CommRing B₁] [Algebra k B₁] [CommRing B₁'] [Algebra k B₁'] {χ : B →ₐ[k] B'}
  {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}

/-- The point of an equivariant map lies over the map of bases. -/
theorem IsEval.apply_algebraMap {h : AffineTorsor.Hom χ T T'} {ψ : O.Q →ₐ[k] T'.A}
    {f : O.sectionAlgebra T →ₐ[k] B'} (hf : O.IsEval h ψ f) (b : B) :
    f (algebraMap B (O.sectionAlgebra T) b) = χ b := by
  have := T'.isTorsor.faithfullyFlat
  refine FaithfulSMul.algebraMap_injective B' T'.A ((hf _).trans ?_)
  show Algebra.TensorProduct.lift h.toAlgHom ψ (fun _ _ ↦ Commute.all _ _)
    (algebraMap B (T.A ⊗[k] O.Q) b) = _
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
    h.map_algebraMap]

/-- The point of an equivariant map is unique. -/
theorem IsEval.unique {h : AffineTorsor.Hom χ T T'} {ψ : O.Q →ₐ[k] T'.A}
    {f f' : O.sectionAlgebra T →ₐ[k] B'} (hf : O.IsEval h ψ f) (hf' : O.IsEval h ψ f') :
    f = f' := by
  have := T'.isTorsor.faithfullyFlat
  exact AlgHom.ext fun e ↦
    FaithfulSMul.algebraMap_injective B' T'.A ((hf e).trans (hf' e).symm)

/-- Points commute with a commutative square of maps of torsors. -/
theorem IsEval.comp_sectionMap_eq {α : B →ₐ[k] B₁} {β : B' →ₐ[k] B₁'} {χ₁ : B₁ →ₐ[k] B₁'}
    {T₁ : AffineTorsor k H B₁} {T₁' : AffineTorsor k H B₁'} {h : AffineTorsor.Hom χ T T'}
    {h₁ : AffineTorsor.Hom χ₁ T₁ T₁'} (a : AffineTorsor.Hom α T T₁)
    (b : AffineTorsor.Hom β T' T₁')
    (hab : h₁.toAlgHom.comp a.toAlgHom = b.toAlgHom.comp h.toAlgHom) {ψ : O.Q →ₐ[k] T'.A}
    {f : O.sectionAlgebra T →ₐ[k] B'} {f₁ : O.sectionAlgebra T₁ →ₐ[k] B₁'}
    (hf : O.IsEval h ψ f) (hf₁ : O.IsEval h₁ (b.toAlgHom.comp ψ) f₁) :
    f₁.comp (O.sectionMap a) = β.comp f := by
  have := T₁'.isTorsor.faithfullyFlat
  refine AlgHom.ext fun e ↦ FaithfulSMul.algebraMap_injective B₁' T₁'.A ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hf₁, ← b.map_algebraMap, hf, coe_sectionMap]
  induction (e : T.A ⊗[k] O.Q) using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x q =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
      AlgHom.comp_apply, map_mul]
    exact congrArg (· * _) (DFunLike.congr_fun hab x)

/-- An equivariant map is determined by its point. -/
theorem eq_of_isEval {h : AffineTorsor.Hom χ T T'} {ψ ψ' : O.Q →ₐ[k] T'.A}
    (hψ : O.coaction.IsEquivariant T'.coaction ψ.toLinearMap)
    (hψ' : O.coaction.IsEquivariant T'.coaction ψ'.toLinearMap)
    {f : O.sectionAlgebra T →ₐ[k] B'} (hf : O.IsEval h ψ f) (hf' : O.IsEval h ψ' f) : ψ = ψ' :=
  (O.existsUnique_equivariant h f hf.apply_algebraMap).unique ⟨hψ, hf⟩ ⟨hψ', hf'⟩

/-- The image of a point along a map of torsors, for any map with the same composite. -/
theorem IsEval.map_of_comp_eq {χ₁ : B' →ₐ[k] B₁'} {χ₂ : B →ₐ[k] B₁'}
    {T₁' : AffineTorsor k H B₁'} {h : AffineTorsor.Hom χ T T'}
    {h₁ : AffineTorsor.Hom χ₁ T' T₁'} {h₂ : AffineTorsor.Hom χ₂ T T₁'}
    (hh : h₁.toAlgHom.comp h.toAlgHom = h₂.toAlgHom) {ψ : O.Q →ₐ[k] T'.A}
    {f : O.sectionAlgebra T →ₐ[k] B'} (hf : O.IsEval h ψ f) :
    O.IsEval h₂ (h₁.toAlgHom.comp ψ) (χ₁.comp f) := fun e ↦ by
  have e₁ := hf.map O h₁ (χ'' := χ₁.comp χ) (fun _ ↦ rfl) e
  exact e₁.trans (DFunLike.congr_fun (by simp only [AffineTorsor.Hom.comp, hh]) _)

end Eval

variable {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}

/-- The points of the two maps of a section are restrictions of one point over the overlap. -/
theorem IsFamilySection.exists_glue {S : Type u} [CommRing S] [Algebra k S]
    {g : R →ₐ[k] S} {T' : TwoChartTorsor H C S} {φ₀ : O.Q →ₐ[k] T'.P₀.A} {φ₁ : O.Q →ₐ[k] T'.P₁.A}
    (hφ : O.IsFamilySection T' φ₀ φ₁) (h : TwoChartTorsor.Hom g T T') :
    ∃ (f₀ : O.sectionAlgebra T.P₀ →ₐ[k] S ⊗[k] C.A₀)
      (f₁ : O.sectionAlgebra T.P₁ →ₐ[k] S ⊗[k] C.A₁),
      (∃ f : O.sectionAlgebra T.P →ₐ[k] S ⊗[k] C.A,
        (∀ x, f (algebraMap (R ⊗[k] C.A) _ x) = Algebra.TensorProduct.map g (AlgHom.id k C.A) x) ∧
          f.comp (O.sectionMap T.ι₀) = ((C.res₀ S).restrictScalars k).comp f₀ ∧
          f.comp (O.sectionMap T.ι₁) = ((C.res₁ S).restrictScalars k).comp f₁) ∧
        O.IsEval h.hom₀ φ₀ f₀ ∧ O.IsEval h.hom₁ φ₁ f₁ := by
  obtain ⟨f₀, hf₀, -⟩ := O.existsUnique_eval h.hom₀ hφ.isEquivariant₀
  obtain ⟨f₁, hf₁, -⟩ := O.existsUnique_eval h.hom₁ hφ.isEquivariant₁
  obtain ⟨f, hf, -⟩ := O.existsUnique_eval h.homOverlap (ψ := T'.ι₀.toAlgHom.comp φ₀) (by
    rw [AlgHom.comp_toLinearMap]
    exact T'.ι₀.isEquivariant.comp hφ.isEquivariant₀)
  refine ⟨f₀, f₁, ⟨f, hf.apply_algebraMap,
    hf₀.comp_sectionMap_eq T.ι₀ T'.ι₀ h.comm₀ hf, ?_⟩, hf₀, hf₁⟩
  rw [hφ.glue] at hf
  exact hf₁.comp_sectionMap_eq T.ι₁ T'.ι₁ h.comm₁ hf

/-- A glued point gives a section. -/
theorem exists_isFamilySection {S : Type u} [CommRing S] [Algebra k S]
    {g : R →ₐ[k] S} {T' : TwoChartTorsor H C S} (h : TwoChartTorsor.Hom g T T')
    {f₀ : O.sectionAlgebra T.P₀ →ₐ[k] S ⊗[k] C.A₀}
    {f₁ : O.sectionAlgebra T.P₁ →ₐ[k] S ⊗[k] C.A₁}
    (h₀ : ∀ x, f₀ (algebraMap (R ⊗[k] C.A₀) _ x) =
      Algebra.TensorProduct.map g (AlgHom.id k C.A₀) x)
    (h₁ : ∀ x, f₁ (algebraMap (R ⊗[k] C.A₁) _ x) =
      Algebra.TensorProduct.map g (AlgHom.id k C.A₁) x)
    (hglue : ∃ f : O.sectionAlgebra T.P →ₐ[k] S ⊗[k] C.A,
      (∀ x, f (algebraMap (R ⊗[k] C.A) _ x) = Algebra.TensorProduct.map g (AlgHom.id k C.A) x) ∧
        f.comp (O.sectionMap T.ι₀) = ((C.res₀ S).restrictScalars k).comp f₀ ∧
        f.comp (O.sectionMap T.ι₁) = ((C.res₁ S).restrictScalars k).comp f₁) :
    ∃ φ₀ φ₁, O.IsFamilySection T' φ₀ φ₁ ∧ O.IsEval h.hom₀ φ₀ f₀ ∧ O.IsEval h.hom₁ φ₁ f₁ := by
  obtain ⟨φ₀, ⟨hφ₀, he₀⟩, -⟩ := O.existsUnique_equivariant h.hom₀ f₀ h₀
  obtain ⟨φ₁, ⟨hφ₁, he₁⟩, -⟩ := O.existsUnique_equivariant h.hom₁ f₁ h₁
  obtain ⟨f, hfm, hfj₀, hfj₁⟩ := hglue
  have hι₀ : O.coaction.IsEquivariant T'.P.coaction (T'.ι₀.toAlgHom.comp φ₀).toLinearMap := by
    rw [AlgHom.comp_toLinearMap]
    exact T'.ι₀.isEquivariant.comp hφ₀
  have hι₁ : O.coaction.IsEquivariant T'.P.coaction (T'.ι₁.toAlgHom.comp φ₁).toLinearMap := by
    rw [AlgHom.comp_toLinearMap]
    exact T'.ι₁.isEquivariant.comp hφ₁
  obtain ⟨g₀, hg₀, -⟩ := O.existsUnique_eval h.homOverlap hι₀
  obtain ⟨g₁, hg₁, -⟩ := O.existsUnique_eval h.homOverlap hι₁
  have e₀ : g₀ = f :=
    algHom_ext_over (O.adjoin_range_sectionMap T.ι₀) hg₀.apply_algebraMap hfm (by
      rintro _ ⟨y, rfl⟩
      exact DFunLike.congr_fun
        ((he₀.comp_sectionMap_eq T.ι₀ T'.ι₀ h.comm₀ hg₀).trans hfj₀.symm) y)
  have e₁ : g₁ = f :=
    algHom_ext_over (O.adjoin_range_sectionMap T.ι₁) hg₁.apply_algebraMap hfm (by
      rintro _ ⟨y, rfl⟩
      exact DFunLike.congr_fun
        ((he₁.comp_sectionMap_eq T.ι₁ T'.ι₁ h.comm₁ hg₁).trans hfj₁.symm) y)
  subst e₀
  exact ⟨φ₀, φ₁, ⟨hφ₀, hφ₁, eq_of_isEval hι₀ hι₁ hg₀ (e₁ ▸ hg₁)⟩, he₀, he₁⟩

variable (O T)

/-- **The universal section.** The sections over the base changes of a family are represented by
an algebra of finite presentation. -/
theorem exists_universal_familySection :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra k P) (κ : R →ₐ[k] P) (TP : TwoChartTorsor H C P)
      (hP : TwoChartTorsor.Hom κ T TP) (ψ₀ : O.Q →ₐ[k] TP.P₀.A) (ψ₁ : O.Q →ₐ[k] TP.P₁.A),
      κ.toRingHom.FinitePresentation ∧ O.IsFamilySection TP ψ₀ ψ₁ ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S] (g : R →ₐ[k] S) (T' : TwoChartTorsor H C S)
        (h : TwoChartTorsor.Hom g T T') (φ₀ : O.Q →ₐ[k] T'.P₀.A) (φ₁ : O.Q →ₐ[k] T'.P₁.A),
        O.IsFamilySection T' φ₀ φ₁ →
        ∃! χ : P →ₐ[k] S, χ.comp κ = g ∧ ∃ h' : TwoChartTorsor.Hom χ TP T',
          (h'.comp hP).maps = h.maps ∧ h'.map₀.comp ψ₀ = φ₀ ∧ h'.map₁.comp ψ₁ = φ₁ := by
  have := O.finitePresentation_sectionAlgebra T.P₀
  have := O.finitePresentation_sectionAlgebra T.P₁
  obtain ⟨P, _, _, κ, p₀, p₁, hκ, hp, huniv⟩ := exists_algebra_gluedPoints (C := C) (R := R)
    (E₀ := O.sectionAlgebra T.P₀) (E₁ := O.sectionAlgebra T.P₁) (E := O.sectionAlgebra T.P)
    (j₀ := O.sectionMap T.ι₀) (j₁ := O.sectionMap T.ι₁) (O.sectionMap_algebraMap T.ι₀)
    (O.sectionMap_algebraMap T.ι₁) (O.adjoin_range_sectionMap T.ι₀)
    (O.adjoin_range_sectionMap T.ι₁) fun {S} _ _ g f₀ hf₀ ↦ by
      let h := T.P.baseChangeHom g
      let h₀ := h.comp T.ι₀ (χ := g.comp ((C.res₀ R).restrictScalars k)) fun _ ↦ rfl
      obtain ⟨ψ, ⟨hψ, hev⟩, -⟩ := O.existsUnique_equivariant h₀ f₀ hf₀
      obtain ⟨f, hf, -⟩ := O.existsUnique_eval h hψ
      exact ⟨f, hf.apply_algebraMap,
        (hf.comp_sectionMap O (h := T.ι₀) fun _ ↦ rfl).unique hev⟩
  obtain ⟨TP, ⟨hP⟩⟩ := T.exists_hom κ
  obtain ⟨ψ₀, ψ₁, hψ, he₀, he₁⟩ := exists_isFamilySection hP hp.map₀ hp.map₁ hp.glue
  refine ⟨P, inferInstance, inferInstance, κ, TP, hP, ψ₀, ψ₁, hκ, hψ,
    fun S _ _ g T' h φ₀ φ₁ hφ ↦ ?_⟩
  obtain ⟨f₀, f₁, hf, hf₀, hf₁⟩ := hφ.exists_glue h
  obtain ⟨χ, ⟨hχ, hχ₀, hχ₁⟩, hχu⟩ :=
    huniv S g f₀ f₁ ⟨hf₀.apply_algebraMap, hf₁.apply_algebraMap, hf⟩
  obtain ⟨h', hh'⟩ := hP.exists_factor hχ.symm h
  have hm₀ : h'.map₀.comp hP.map₀ = h.map₀ := congrArg (·.1) hh'
  have hm₁ : h'.map₁.comp hP.map₁ = h.map₁ := congrArg (·.2.1) hh'
  refine ⟨χ, ⟨hχ, h', hh', ?_, ?_⟩, fun χ' ⟨hχ', h'', hh'', e₀, e₁⟩ ↦ hχu χ' ⟨hχ', ?_, ?_⟩⟩
  · have h₂ := IsEval.map_of_comp_eq (h := hP.hom₀) (h₁ := h'.hom₀) (h₂ := h.hom₀) hm₀ he₀
    rw [hχ₀] at h₂
    exact eq_of_isEval (hψ.map h').isEquivariant₀ hφ.isEquivariant₀ h₂ hf₀
  · have h₂ := IsEval.map_of_comp_eq (h := hP.hom₁) (h₁ := h'.hom₁) (h₂ := h.hom₁) hm₁ he₁
    rw [hχ₁] at h₂
    exact eq_of_isEval (hψ.map h').isEquivariant₁ hφ.isEquivariant₁ h₂ hf₁
  · refine (IsEval.map_of_comp_eq (h := hP.hom₀) (h₁ := h''.hom₀) (h₂ := h.hom₀)
      (congrArg (·.1) hh'') he₀).unique ?_
    exact e₀.symm ▸ hf₀
  · refine (IsEval.map_of_comp_eq (h := hP.hom₁) (h₁ := h''.hom₁) (h₂ := h.hom₁)
      (congrArg (·.2.1) hh'') he₁).unique ?_
    exact e₁.symm ▸ hf₁

variable {O T}

/-- **Orbit points form an open set of parameters.** Finitely many parameters where a section
consists of orbit points, not all vanishing at a point where it does. -/
theorem IsFamilySection.exists_pointLocus [IsNoetherianRing R] {ψ₀ : O.Q →ₐ[k] T.P₀.A}
    {ψ₁ : O.Q →ₐ[k] T.P₁.A} (hψ : O.IsFamilySection T ψ₀ ψ₁) :
    ∃ s : Finset R,
      (∀ g ∈ s, ∀ (S : Type u) [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
        (T' : TwoChartTorsor H C S) (h : TwoChartTorsor.Hom f T T'), IsUnit (f g) →
          O.IsPoint T'.P₀ (h.map₀.comp ψ₀) ∧ O.IsPoint T'.P₁ (h.map₁.comp ψ₁)) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (f : R →ₐ[k] K) (T' : TwoChartTorsor H C K)
        (h : TwoChartTorsor.Hom f T T'), O.IsPoint T'.P₀ (h.map₀.comp ψ₀) →
          O.IsPoint T'.P₁ (h.map₁.comp ψ₁) → ∃ g ∈ s, f g ≠ 0 := by
  obtain ⟨s₀, -, hs₀⟩ := O.exists_finset_orbit T.P₀
  obtain ⟨s₁, -, hs₁⟩ := O.exists_finset_orbit T.P₁
  let id₀ := AffineTorsor.Hom.id T.P₀
  let id₁ := AffineTorsor.Hom.id T.P₁
  obtain ⟨f₀, hf₀, -⟩ := O.existsUnique_eval id₀ hψ.isEquivariant₀
  obtain ⟨f₁, hf₁, -⟩ := O.existsUnique_eval id₁ hψ.isEquivariant₁
  let J₀ : Ideal (R ⊗[k] C.A₀) := Ideal.span (f₀ '' (s₀ : Set _))
  let J₁ : Ideal (R ⊗[k] C.A₁) := Ideal.span (f₁ '' (s₁ : Set _))
  have hJ₀ : J₀.map (algebraMap _ T.P₀.A) = Ideal.span (Set.range fun j ↦ ψ₀ (O.q j)) :=
    hs₀ id₀ ψ₀ f₀ hf₀
  have hJ₁ : J₁.map (algebraMap _ T.P₁.A) = Ideal.span (Set.range fun j ↦ ψ₁ (O.q j)) :=
    hs₁ id₁ ψ₁ f₁ hf₁
  -- the ideals along maps of torsors
  have key : ∀ {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
      {α : A →ₐ[k] A'} {P : AffineTorsor k H A} {P' : AffineTorsor k H A'}
      (a : AffineTorsor.Hom α P P') {J : Ideal A} {ψ : O.Q →ₐ[k] P.A},
      J.map (algebraMap A P.A) = Ideal.span (Set.range fun j ↦ ψ (O.q j)) →
      (J.map α).map (algebraMap A' P'.A) =
        Ideal.span (Set.range fun j ↦ a.toAlgHom.comp ψ (O.q j)) := by
    intro A A' _ _ _ _ α P P' a J ψ hJ
    have h2 := congrArg (Ideal.map a.toAlgHom.toRingHom) hJ
    rw [Ideal.map_map, Ideal.map_span, ← Set.range_comp] at h2
    rw [← show Ideal.map α.toRingHom J = J.map α from rfl, Ideal.map_map]
    refine Eq.trans ?_ h2
    congr 1
    exact RingHom.ext fun x ↦ (a.map_algebraMap x).symm
  have hg₀ := key T.ι₀ hJ₀
  have hg₁ := key T.ι₁ hJ₁
  rw [hψ.glue] at hg₀
  have := T.P.isTorsor.faithfullyFlat
  have heq : J₀.map (C.res₀ R) = J₁.map (C.res₁ R) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := T.P.A) (J₀.map (C.res₀ R)),
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := T.P.A) (J₁.map (C.res₁ R))]
    exact congrArg (Ideal.comap _) (hg₀.trans hg₁.symm)
  let I : Ideal R := J₀.comap (algebraMap R _) ⊓ J₁.comap (algebraMap R _)
  obtain ⟨s, hs⟩ : I.FG := IsNoetherian.noetherian I
  refine ⟨s, fun g hg S _ _ f T' h hu ↦ ?_, fun K _ _ f T' h h₀ h₁ ↦ ?_⟩
  · obtain ⟨hgI₀, hgI₁⟩ : g ∈ I := hs ▸ Ideal.subset_span hg
    have top : ∀ {A : Type u} [CommRing A] [Algebra k A] {J : Ideal (R ⊗[k] A)},
        algebraMap R (R ⊗[k] A) g ∈ J →
          J.map (Algebra.TensorProduct.map f (AlgHom.id k A)) = ⊤ := fun {A} _ _ {J} hJ ↦ by
      refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hJ) ?_
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
        Algebra.TensorProduct.map_tmul, map_one]
      exact hu.map (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] A)
    exact ⟨⟨(hψ.map h).isEquivariant₀,
        (O.span_eq_top_iff_of_map_eq (key h.hom₀ hJ₀)).2 (top hgI₀)⟩,
      ⟨(hψ.map h).isEquivariant₁, (O.span_eq_top_iff_of_map_eq (key h.hom₁ hJ₁)).2 (top hgI₁)⟩⟩
  · by_contra! hsf
    let p := RingHom.ker f.toRingHom
    have : p.IsPrime := RingHom.ker_isPrime _
    have hI : I ≤ p := hs ▸ Ideal.span_le.2 hsf
    let j : p.ResidueField →ₐ[k] K := Ideal.ResidueField.liftₐ p f le_rfl
      fun x hx ↦ IsUnit.mk0 _ hx
    have hj : j.comp (IsScalarTower.toAlgHom k R p.ResidueField) = f :=
      AlgHom.ext fun x ↦ Ideal.ResidueField.liftₐ_algebraMap p f le_rfl
        (fun x hx ↦ IsUnit.mk0 _ hx) x
    have top : ∀ {A : Type u} [CommRing A] [Algebra k A] (J : Ideal (R ⊗[k] A)),
        J.map (Algebra.TensorProduct.map f (AlgHom.id k A)) = ⊤ →
          J.map (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R p.ResidueField)
            (AlgHom.id k A)) = ⊤ := fun J hJ ↦ by
      refine Algebra.TensorProduct.eq_top_of_map_eq_top j _ ?_
      rw [Ideal.map_mapₐ, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, hj, hJ]
    obtain ⟨g, hgp, hg⟩ := C.exists_notMem_algebraMap_mem J₀ J₁
      (fun b hb ↦ Ideal.exists_pow_mul_mem_of_mem_map (C.res₀ R).toRingHom (C.res₀_tmul_t R)
        (C.exists_pow_res₀ R) J₀ (heq ▸ Ideal.mem_map_of_mem (C.res₁ R) hb :
          C.res₁ R b ∈ J₀.map (C.res₀ R)))
      (fun b hb ↦ Ideal.exists_pow_mul_mem_of_mem_map (C.res₁ R).toRingHom (C.res₁_tmul_s R)
        (C.exists_pow_res₁ R) J₁ (heq ▸ Ideal.mem_map_of_mem (C.res₀ R) hb :
          C.res₀ R b ∈ J₁.map (C.res₁ R)))
      p (top J₀ ((O.span_eq_top_iff_of_map_eq (key h.hom₀ hJ₀)).1 h₀.span_eq_top))
      (top J₁ ((O.span_eq_top_iff_of_map_eq (key h.hom₁ hJ₁)).1 h₁.span_eq_top))
    exact hgp (hI hg)

end LanglandsSpectral.OrbitChart
