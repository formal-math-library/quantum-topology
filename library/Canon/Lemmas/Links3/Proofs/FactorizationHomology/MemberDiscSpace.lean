import Canon.Lemmas.Links3.Proofs.FactorizationHomology.FramedDiscSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscSpaceLanding

/-!
# Discs in framed families of manifolds

In the proofs a framed member is a framed family of manifolds over a simplex, and the simplices of
its disc space are families of discs in it. Officially (`Published3.framedDiscSpace`) the discs lie
in one framed manifold. The member of the family at a parameter is such a manifold, and the discs
over that parameter are the discs in it.

## Main results

* `Published3.Links.MemberDiscSpace.exists_isWeakEquivalence_discsOver`: the discs over a parameter
  and the official space are weakly equivalent.
* `Published3.Links.MemberDiscSpace.exists_isWeakEquivalence`: over a point the disc space and the
  official space are weakly equivalent.
-/

noncomputable section

namespace Published3.Links.MemberDiscSpace

open CategoryTheory Opposite Set Canon Canon.Bordism

variable {n : ℕ} {a : SimplexCategory}

/-- The member of a framed family at a parameter is a framed submanifold of some `ℝ^r × ℝ^n`. -/
theorem exists_fibreLE (T : FramedMember n a) (p : TopologicalSimplex a.len) :
    ∃ (r : ℕ) (M : FramedSubmanifold n ((Fin r → ℝ) × (Fin n → ℝ))),
      T.FibreLE p (M.openMember ⊤) point₀ ∧ (M.openMember ⊤).FibreLE point₀ T p := by
  obtain ⟨r, hr, hT⟩ := T.exists_chart
  let C : Set ((Fin r → ℝ) × (Fin n → ℝ)) := {v | (inclLinear n r v, p) ∈ T.carrier}
  have hC : C = {v | (v, p) ∈ inclPoint r ⁻¹' T.carrier} :=
    Set.ext fun v => (iff_of_eq (congrArg (· ∈ T.carrier) (inclPoint_eq (v, p)))).symm
  have hspan (v : C) : (Submodule.span ℝ (tangentConeAt ℝ C v.1)).map
      (inclLinear n r).toLinearMap = verticalTangent T.carrier (inclLinear n r v.1, p) :=
    (congrArg (fun S => (Submodule.span ℝ (tangentConeAt ℝ S v.1)).map _) hC).trans
      ((verticalTangent_inclPoint hr (v.1, p)).symm.trans
        (congrArg (verticalTangent T.carrier) (inclPoint_eq (v.1, p))))
  have hvec (v : C) (i : Fin n) : inclLinear n r (projLinear n r
      (T.framing.vec ⟨(inclLinear n r v.1, p), v.2⟩ i)) =
        T.framing.vec ⟨(inclLinear n r v.1, p), v.2⟩ i := by
    obtain ⟨w, -, hw⟩ := (hspan v).ge ((T.framing.span_eq ⟨_, v.2⟩).le
      (Submodule.subset_span (mem_range_self i)))
    rw [← hw]
    exact congrArg _ (projLinear_inclLinear w)
  let M : FramedSubmanifold n ((Fin r → ℝ) × (Fin n → ℝ)) :=
    { carrier := C
      isSubmanifold := by
        convert hT.preimage (f := fun _ : PUnit.{1} => p) continuous_const using 1
        rw [hC]
        exact Set.ext fun _ => and_iff_left trivial
      vec v i := projLinear n r (T.framing.vec ⟨(inclLinear n r v.1, p), v.2⟩ i)
      continuous_vec := continuous_pi fun i => (projLinear n r).continuous.comp
        ((continuous_apply i).comp (T.framing.continuous_vec.comp
          ((((inclLinear n r).continuous.comp continuous_subtype_val).prodMk
            continuous_const).subtype_mk _)))
      linearIndependent v := .of_comp (inclLinear n r).toLinearMap (by
        simpa [Function.comp_def, hvec v] using T.framing.linearIndependent _)
      span_eq v := by
        refine Submodule.map_injective_of_injective (f := (inclLinear n r).toLinearMap)
          (Function.LeftInverse.injective projLinear_inclLinear) ?_
        rw [hspan v, Submodule.map_span, ← range_comp]
        exact (congrArg _ (congrArg range (funext (hvec v)))).trans (T.framing.span_eq ⟨_, v.2⟩) }
  have key (v : C) : ∃ h : (inclLinear n r v.1, point₀) ∈ M.overPoint ⊤,
      (M.overPointFraming ⊤).vec ⟨_, h⟩ = T.framing.vec ⟨(inclLinear n r v.1, p), v.2⟩ := by
    refine ⟨⟨v, ⟨v, trivial, rfl⟩, rfl⟩, funext fun i => Eq.trans ?_ (hvec v i)⟩
    exact congrArg (fun w => inclLinear n r (M.vec w i))
      (FramedSubmanifold.underPoint_inclLinear rfl)
  refine ⟨r, M, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨⟨v, s⟩, hq⟩ := exists_inclPoint (hr _ he)
    obtain rfl : inclLinear n r v = e := congrArg Prod.fst ((inclPoint_eq _).symm.trans hq)
    exact key ⟨v, he⟩
  · have ⟨_, ⟨v, _, h₁⟩, h₂⟩ := he
    obtain rfl : inclLinear n r v.1 = e := (congrArg (inclLinear n r) h₁).trans h₂
    exact ⟨v.2, (key v).2.symm⟩

/-- Over a point framed families with the same member are equal. -/
theorem eq_of_fibreLE {T W : FramedMember n (.mk 0)} (h : T.FibreLE point₀ W point₀)
    (h' : W.FibreLE point₀ T point₀) : T = W := by
  obtain ⟨C, hC, φ⟩ := T
  obtain ⟨D, hD, ψ⟩ := W
  obtain rfl : C = D := Set.ext fun ⟨e, s⟩ => by
    obtain rfl := eq_point₀ s
    exact ⟨fun he => (h e he).1, fun he => (h' e he).1⟩
  obtain rfl : φ = ψ := Framing.ext (funext fun ⟨⟨e, s⟩, he⟩ => by
    obtain rfl := eq_point₀ s
    exact (h e he).2.symm)
  rfl

/-- Over a point all discs lie over the same parameter. -/
theorem isIso_ι_discsOver (T : FramedMember n (.mk 0)) (X : SegalGamma)
    (p : TopologicalSimplex 0) : IsIso (T.discsOver X p).ι := by
  have h : T.discsOver X p = ⊤ := by
    ext L d
    exact iff_of_true (ContinuousMap.ext fun _ => (eq_point₀ _).trans (eq_point₀ p).symm) trivial
  rw [h]
  exact (SSet.Subcomplex.topIso _).isIso_hom

/-- **Discs in a framed manifold.** The disc space of a framed submanifold, seen as a framed member
over a point, is the space of the families of framed embeddings. -/
def discSpaceIso {r : ℕ} (M : FramedSubmanifold n ((Fin r → ℝ) × (Fin n → ℝ))) (k : ℕ) :
    (M.openMember ⊤).discSpace (SegalGamma.mk k) ≅ FramedEmbeddingFamily.space M k :=
  FramedSubmanifold.discSpaceIsoLanding k M ⊤ ≪≫
    SSet.Subcomplex.eqToIso (eq_top_iff.2 fun _ _ _ _ _ _ => trivial) ≪≫ SSet.Subcomplex.topIso _

/-- **Discs in framed families.** The space of `k` discs in the member of a framed family at a
parameter has a weak equivalence to the official space of framed embeddings of `k` discs in that
member, bijective on points. -/
theorem exists_isWeakEquivalence_discsOver (T : FramedMember n a) (p : TopologicalSimplex a.len)
    (k : ℕ) :
    ∃ (r : ℕ) (M : FramedSubmanifold n ((Fin r → ℝ) × (Fin n → ℝ)))
      (f : (T.discsOver (SegalGamma.mk k) p : SSet) ⟶
        framedDiscSpace (M.toFramedManifold (.id ℝ _) Function.injective_id) k),
      (T.FibreLE p (M.openMember ⊤) point₀ ∧ (M.openMember ⊤).FibreLE point₀ T p) ∧
        IsWeakEquivalence f ∧ Function.Bijective (f.app (op (.mk 0))) := by
  obtain ⟨r, M, h, h'⟩ := exists_fibreLE T p
  obtain ⟨f, hf, hf', -⟩ := FramedDiscSpace.exists_isWeakEquivalence k M (.id ℝ _)
    Function.injective_id
  have := FramedMember.isIso_discsOverMap h h' (SegalGamma.mk k)
  have := isIso_ι_discsOver (M.openMember ⊤) (SegalGamma.mk k) point₀
  let g : (T.discsOver (SegalGamma.mk k) p : SSet) ⟶ FramedEmbeddingFamily.space M k :=
    FramedMember.discsOverMap h _ ≫ ((M.openMember ⊤).discsOver _ point₀).ι ≫ (discSpaceIso M k).hom
  refine ⟨r, M, g ≫ f, ⟨h, h'⟩, (IsWeakEquivalence.of_isIso g).comp hf, ?_⟩
  exact hf'.comp ((isIso_iff_bijective (g.app _)).1 inferInstance)

/-- **Discs in framed families over a point.** A framed member over a point is a framed submanifold
of some `ℝ^r × ℝ^n`, and its space of `k` discs has a weak equivalence to the official space of
framed embeddings of `k` discs in that manifold, bijective on points. -/
theorem exists_isWeakEquivalence (T : FramedMember n (.mk 0)) (k : ℕ) :
    ∃ (r : ℕ) (M : FramedSubmanifold n ((Fin r → ℝ) × (Fin n → ℝ)))
      (f : T.discSpace (SegalGamma.mk k) ⟶
        framedDiscSpace (M.toFramedManifold (.id ℝ _) Function.injective_id) k),
      M.openMember ⊤ = T ∧ IsWeakEquivalence f ∧ Function.Bijective (f.app (op (.mk 0))) := by
  obtain ⟨r, M, h, h'⟩ := exists_fibreLE T point₀
  obtain rfl := eq_of_fibreLE h' h
  obtain ⟨f, hf, hf', -⟩ := FramedDiscSpace.exists_isWeakEquivalence k M (.id ℝ _)
    Function.injective_id
  exact ⟨r, M, (discSpaceIso M k).hom ≫ f, rfl, (IsWeakEquivalence.of_isIso _).comp hf,
    hf'.comp ((isIso_iff_bijective ((discSpaceIso M k).hom.app _)).1 inferInstance)⟩

end Published3.Links.MemberDiscSpace
