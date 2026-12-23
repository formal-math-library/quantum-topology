import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromDetection
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Base change of a section of a trivial fibration along an isofibration

A section `s` of a trivial fibration `q` is a deformation retract relative to its image, over
`q`; the deformation lifts along an isofibration, so the base change of `s` along an isofibration
is an equivalence.

## Main results

* `InfinityCat.exists_deformation_of_section`
* `InfinityCat.isEquivalence_of_isPullback_section`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A A' N P : SSet.{u}} {q : A' ⟶ A} {s : A ⟶ A'}

/-- A trivial fibration deforms into a section over its base, relative to the section, by an
invertible transformation. -/
theorem exists_deformation_of_section [Quasicategory A'] [Quasicategory A]
    (hq : trivialFibrations q) (hs : s ≫ q = 𝟙 A) :
    ∃ V : A' ⊗ Δ[1] ⟶ A', ι₀ ≫ V = 𝟙 A' ∧ ι₁ ≫ V = q ≫ s ∧ V ≫ q = fst _ _ ≫ q ∧
      s ▷ Δ[1] ≫ V = fst _ _ ≫ s ∧ IsInvertibleTransformation V := by
  let S : A'.Subcomplex := Subcomplex.range s
  have hS : S.ι ≫ q ≫ s = S.ι := by
    ext d ⟨_, a, rfl⟩
    exact congrArg (s.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app hs d) a)
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S (fst _ _ ≫ S.ι) (𝟙 A') (q ≫ s)
    (by rw [ι₀_fst_assoc, Category.comp_id]) (by rw [ι₁_fst_assoc, hS])
  let U : (A' ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hU : ∀ (d : SimplexCategoryᵒᵖ) (k : A'.obj d) (j : Fin 2),
      (k, endSimplex d j) ∈ U.obj d := fun d k j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have sq : CommSq f U.ι q (fst _ _ ≫ q) := ⟨by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    obtain ⟨⟨k, t⟩, hy⟩ := y
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with ht | hk
    · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact congrArg (q.app d) (hf₀ d ⟨(k, _), hy⟩ rfl)
      · exact (congrArg (q.app d) (hf₁ d ⟨(k, _), hy⟩ rfl)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hs d) (q.app d k))
    · exact congrArg (q.app d) (hfS d ⟨(k, t), hy⟩ hk)⟩
  have := hq U.ι (MorphismProperty.monomorphisms.infer_property _)
  have h₀ : ι₀ ≫ sq.lift = 𝟙 A' := by
    ext d k
    exact (congrArg (fun ψ => ψ.app d ⟨(k, endSimplex d 0), hU d k 0⟩) sq.fac_left).trans
      (hf₀ d _ rfl)
  have h₁ : ι₁ ≫ sq.lift = q ≫ s := by
    ext d k
    exact (congrArg (fun ψ => ψ.app d ⟨(k, endSimplex d 1), hU d k 1⟩) sq.fac_left).trans
      (hf₁ d _ rfl)
  refine ⟨sq.lift, h₀, h₁, sq.fac_right, ?_, fun k => ?_⟩
  · ext d ⟨a, t⟩
    have ha : s.app d a ∈ S.obj d := ⟨a, rfl⟩
    exact (congrArg (fun ψ => ψ.app d ⟨(s.app d a, t),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ha)⟩) sq.fac_left).trans (hfS d _ ha)
  have hq' : ∀ z, IsInitialOver q z := fun z n σ τ h _ => by
    have := hq (∂Δ[n + 1] : Subcomplex.{u} _).ι (MorphismProperty.monomorphisms.infer_property _)
    exact ⟨(CommSq.mk h).lift, CommSq.fac_left _, CommSq.fac_right _⟩
  let E : Edge (X := A') _ _ :=
    Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ sq.lift))
  have hE : (E.map q).edge = (Edge.id (q.app _ k)).edge := by
    change q.app _ (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.fac_right]
    exact component_fst_comp _ k
  obtain ⟨I⟩ := (isInvertibleEdge_of_edge_eq (f := Edge.id _) hE.symm
    (isInvertibleEdge_id _)).nonempty_invStruct
  exact (isInvertibleEdge_iff_edge _).2 ((hq' _).isInvertibleEdge (hq' _) E I)

/-- **The base change of a section of a trivial fibration along an isofibration is an
equivalence.** -/
theorem isEquivalence_of_isPullback_section [Quasicategory A] {r : N ⟶ A'} (hr : IsIsofibration r)
    (hq : trivialFibrations q) (hs : s ≫ q = 𝟙 A) {j : P ⟶ N} {p : P ⟶ A}
    (sq : IsPullback j p r s) : IsEquivalence j := by
  obtain ⟨hN, hA', hri, -⟩ := id hr
  have : InnerFibration p := Straightening.innerFibration_of_isPullback sq hri
  have : Quasicategory P := quasicategory_of_innerFibration p
  obtain ⟨V, hV₀, hV₁, hVq, hVs, hV⟩ := exists_deformation_of_section hq hs
  obtain ⟨H, hH₀, hHr, hH⟩ := hr.exists_lift_transformation (𝟙 N) (r ▷ Δ[1] ≫ V)
    (by rw [ι₀_comp_assoc, hV₀, Category.id_comp, Category.comp_id]) (hV.restrict r)
  let g : N ⟶ P := sq.lift (ι₁ ≫ H) (r ≫ q)
    (by rw [Category.assoc, hHr, ι₁_comp_assoc, hV₁, Category.assoc])
  let K : P ⊗ Δ[1] ⟶ P := sq.lift (j ▷ Δ[1] ≫ H) (fst _ _ ≫ p) (by
    rw [Category.assoc, hHr, ← comp_whiskerRight_assoc, sq.w, comp_whiskerRight_assoc, hVs,
      whiskerRight_fst_assoc, Category.assoc])
  refine ⟨inferInstance, hN, g, ⟨K, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, fun k => ?_⟩, ?_⟩
  · rw [Category.assoc, sq.lift_fst, ι₀_comp_assoc, hH₀, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, sq.lift_snd, ι₀_fst_assoc, Category.id_comp]
  · rw [Category.assoc, sq.lift_fst, ι₁_comp_assoc, Category.assoc, sq.lift_fst]
  · rw [Category.assoc, sq.lift_snd, ι₁_fst_assoc, Category.assoc, sq.lift_snd, reassoc_of% sq.w,
      hs, Category.comp_id]
  · let E : Edge (X := P) _ _ :=
      Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K))
    refine IsInvertibleEdge.of_isPullback hri sq.flip E
      (isInvertibleEdge_of_edge_eq (f := Edge.id (p.app _ k)) ?_ (isInvertibleEdge_id _))
      (isInvertibleEdge_of_edge_eq ?_ (hH.restrict j k))
    · change _ = p.app _ (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_snd]
      exact (component_fst_comp p k).symm
    · change SSet.yonedaEquiv _ = j.app _ (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst]
  · exact AreNaturallyEquivalent.symm ⟨H, hH₀, by rw [sq.lift_fst], hH⟩

end InfinityCat
