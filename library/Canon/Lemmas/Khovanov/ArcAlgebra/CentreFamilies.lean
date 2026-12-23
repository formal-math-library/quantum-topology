import Canon.Lemmas.Khovanov.ArcAlgebra.CentreDegree

/-!
# Compatible families as a cohomology ring

For each matching `a` let a space receive the power of an even sphere over the arcs of `a`.  If
its cohomology ring is the ring of the families that agree on the powers over the circles of two
matchings, then it is the ring of compatible families, degree by degree.
-/

open scoped TensorProduct Classical

noncomputable section

namespace ArcAlgebra

open AlgebraicTopology CrossinglessMatching

variable {S : Type} [TopologicalSpace S] {d : ℕ} {x : singularCohomologyB ℤ S ℤ d} {e : S}
  {n : ℕ} {P : Type} [TopologicalSpace P]

/-- Compatible families are the families of classes that agree on the circles. -/
theorem torusHom_mem_compatibleFamilies_iff (hx : IsSphereClass ℤ d x e) (heven : Even d)
    (hd : d ≠ 0) (u : (a : CrossinglessMatching n) → Summand ℤ (DualNumber ℤ) a a) :
    u ∈ compatibleFamilies ℤ (DualNumber ℤ) n ↔ ∀ a b,
      singularCohomologyRingMap ℤ (precompMap S (arcCircleLeft a b))
          (hx.torusHom heven hd _ (u a)) =
        singularCohomologyRingMap ℤ (precompMap S (arcCircleRight a b))
          (hx.torusHom heven hd _ (u b)) := by
  rw [mem_compatibleFamilies, forall_comm]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  rw [← (hx.torusHom_bijective heven hd _).1.eq_iff, ← hx.torusHom_mergeHom,
    ← hx.torusHom_mergeHom]
  rfl

/-- A space with that restriction map has the compatible families as cohomology ring. -/
theorem exists_algEquiv_compatibleFamilies (hx : IsSphereClass ℤ d x e) (heven : Even d)
    (hd : d ≠ 0) (ι : (a : CrossinglessMatching n) → C(Quotient (a.circles a) → S, P))
    (hinj : ∀ γ, (∀ a, singularCohomologyRingMap ℤ (ι a) γ = 0) → γ = 0)
    (hrange : ∀ f : (a : CrossinglessMatching n) →
        DirectSum ℕ fun i => singularCohomologyB ℤ (Quotient (a.circles a) → S) ℤ i,
      (∃ γ, ∀ a, singularCohomologyRingMap ℤ (ι a) γ = f a) ↔ ∀ a b,
        singularCohomologyRingMap ℤ (precompMap S (arcCircleLeft a b)) (f a) =
          singularCohomologyRingMap ℤ (precompMap S (arcCircleRight a b)) (f b)) :
    ∃ e : (DirectSum ℕ fun i => singularCohomologyB ℤ P ℤ i) ≃ₐ[ℤ]
        compatibleFamilies ℤ (DualNumber ℤ) n,
      ∀ γ a, hx.torusHom heven hd _ ((e γ : (a : CrossinglessMatching n) →
          Summand ℤ (DualNumber ℤ) a a) a) = singularCohomologyRingMap ℤ (ι a) γ := by
  let T : ∀ a : CrossinglessMatching n, Summand ℤ (DualNumber ℤ) a a ≃ₐ[ℤ]
      DirectSum ℕ fun i => singularCohomologyB ℤ (Quotient (a.circles a) → S) ℤ i := fun a =>
    AlgEquiv.ofBijective _ (hx.torusHom_bijective heven hd _)
  let Ψ : (DirectSum ℕ fun i => singularCohomologyB ℤ P ℤ i) →ₐ[ℤ]
      ((a : CrossinglessMatching n) → Summand ℤ (DualNumber ℤ) a a) :=
    AlgHom.pi fun a => (T a).symm.toAlgHom.comp (singularCohomologyRingMap ℤ (ι a))
  have hT : ∀ γ a, hx.torusHom heven hd _ (Ψ γ a) = singularCohomologyRingMap ℤ (ι a) γ :=
    fun γ a => (T a).apply_symm_apply _
  have hmem : ∀ γ, Ψ γ ∈ compatibleFamilies ℤ (DualNumber ℤ) n := fun γ => by
    refine (torusHom_mem_compatibleFamilies_iff hx heven hd _).2 fun a b => ?_
    rw [hT, hT]
    exact (hrange _).1 ⟨γ, fun _ => rfl⟩ a b
  refine ⟨AlgEquiv.ofBijective (Ψ.codRestrict _ hmem) ⟨?_, ?_⟩, hT⟩
  · refine (injective_iff_map_eq_zero _).2 fun γ hγ => hinj γ fun a => ?_
    rw [← hT, show Ψ γ = 0 from congrArg Subtype.val hγ]
    exact map_zero _
  · rintro ⟨u, hu⟩
    obtain ⟨γ, hγ⟩ := (hrange _).2 ((torusHom_mem_compatibleFamilies_iff hx heven hd u).1 hu)
    exact ⟨γ, Subtype.ext (funext fun a =>
      (hx.torusHom_bijective heven hd _).1 ((hT γ a).trans (hγ a)))⟩

/-- A class is homogeneous when its restrictions are. -/
theorem isHomogeneous_iff_forall_restrict
    (ι : (a : CrossinglessMatching n) → C(Quotient (a.circles a) → S, P))
    (hinj : ∀ γ, (∀ a, singularCohomologyRingMap ℤ (ι a) γ = 0) → γ = 0)
    (γ : DirectSum ℕ fun i => singularCohomologyB ℤ P ℤ i) (k : ℤ) :
    (∀ i : ℕ, (i : ℤ) ≠ k → γ i = 0) ↔
      ∀ a, ∀ i : ℕ, (i : ℤ) ≠ k → singularCohomologyRingMap ℤ (ι a) γ i = 0 := by
  refine ⟨fun h a i hi => by rw [singularCohomologyRingMap_apply, h i hi, map_zero],
    fun h i hi => ?_⟩
  have h0 := hinj (DirectSum.of (fun i => singularCohomologyB ℤ P ℤ i) i (γ i)) fun a => by
    refine (singularCohomologyRingMap_of ℤ (ι a) i (γ i)).trans ?_
    rw [← singularCohomologyRingMap_apply, h a i hi, map_zero]
  refine (DirectSum.of_eq_same i (γ i)).symm.trans ((DFunLike.congr_fun h0 i).trans ?_)
  rfl

end ArcAlgebra

namespace KhovanovArc

open AlgebraicTopology

variable {S : Type} [TopologicalSpace S] {x : singularCohomologyB ℤ S ℤ 2} {e : S}
  {n : ℕ} [Fintype (CrossinglessMatching n)]

/-- The degree of a central element is that of the class of its family. -/
theorem isHomogeneous_iff_torusHom (hx : IsSphereClass ℤ 2 x e) (heven : Even 2) (hd : 2 ≠ 0)
    {z : Generator (vertical n) (verticalState n) → ℤ}
    {u : (a : CrossinglessMatching n) → _root_.ArcAlgebra.Summand ℤ (DualNumber ℤ) a a}
    (h : _root_.ArcAlgebra.diagonal ℤ (DualNumber ℤ) n u = toArc z) (k : ℤ) :
    (∀ g, z g ≠ 0 → Generator.degree g = k) ↔
      ∀ a, ∀ i : ℕ, (i : ℤ) ≠ k → hx.torusHom heven hd _ (u a) i = 0 :=
  (isHomogeneous_iff h k).trans
    (forall_congr' fun a => (hx.torusHom_isHomogeneous_iff heven hd k (u a)).symm)

end KhovanovArc
