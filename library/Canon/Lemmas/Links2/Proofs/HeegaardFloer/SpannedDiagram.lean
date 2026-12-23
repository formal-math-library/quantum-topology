/-
The diagrams whose circles span are those with trivial first homology.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Spanned
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Links2.HeegaardHomology.CurveClass
import Canon.Lemmas.Surface.HomologyByCircleMaps
import Canon.Published2.HeegaardHomology

/-!
# Diagrams whose circles span

The proofs say that the circles of a pointed diagram span when the winding numbers along every loop
of the surface are an integral combination of those along the circles.  On a closed surface the
winding numbers of the maps to the circle determine the homology class of a loop, so this is the
condition that the first homology group of the diagram is trivial, as for a diagram of an integral
homology sphere.

## Main result

* `Published2.Links.SpannedDiagram.isSpanned_iff`: the circles of a pointed diagram span exactly
  when its first homology group is trivial.
-/

open AlgebraicTopology FundamentalGroup FloerAnalysis Published2.HeegaardHomology

noncomputable section

namespace Published2.Links.SpannedDiagram

variable {S : Type} [TopologicalSpace S]

/-- The homology class of a closed curve. -/
abbrev curveClass (c : C(Circle, S)) : H1 S :=
  (Homology.hurewiczMap (c 1) (fromPath (.mk (circleLoop c)))).toAdd

/-- Every class of degree one is the class of a closed curve. -/
theorem curveClass_surjective [PathConnectedSpace S] :
    Function.Surjective (curveClass : C(Circle, S) → H1 S) := fun x => by
  obtain ⟨o⟩ := (inferInstance : Nonempty S)
  obtain ⟨a, ha⟩ := (Homology.bijective_lift_hurewiczMap o).2 (.ofAdd x)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨c, hc⟩ := exists_representsLoop_self g
  exact ⟨c, congrArg Multiplicative.toAdd ((hurewiczMap_circleLoop hc).trans ha)⟩

/-- On a closed surface the winding numbers of the maps to the circle embed the first homology
group in a group of homomorphisms. -/
theorem exists_winding {g : ℕ} (hS : Surface.IsOfType S g 0 0) :
    ∃ W : H1 S →+ Bruschlinsky.H1 S →+ ℤ, Function.Injective W ∧
      ∀ c a, W (curveClass c) a = Bruschlinsky.degree c a := by
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  obtain ⟨o⟩ := hS.nonempty
  obtain ⟨e⟩ := hS.nonempty_addEquiv_abelianization_of_closed o
  let E : Additive (Abelianization (FundamentalGroup S o)) ≃+ H1 S :=
    MulEquiv.toAdditiveLeft (Homology.hurewiczIso o)
  refine ⟨(Bruschlinsky.loopPairing o).flip.comp E.symm.toAddMonoidHom,
    (injective_iff_map_eq_zero _).2 fun x hx => ?_, fun c a => ?_⟩
  · exact E.symm.injective ((AddCommGroup.eq_zero_of_forall_pairing_eq_zero e
      (Bruschlinsky.loopPairing o) (Bruschlinsky.eq_zero_of_loopPairing_eq_zero o)
      (hS.finrank_H1.2.2 rfl).ge fun a => DFunLike.congr_fun hx a).trans (map_zero _).symm)
  · obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
    obtain ⟨g, hg⟩ := exists_representsLoop o c
    have hc : E.symm (curveClass c) = Additive.ofMul (Abelianization.of g) := by
      rw [E.symm_apply_eq]
      exact congrArg Multiplicative.toAdd (hurewiczMap_circleLoop hg)
    show Bruschlinsky.loopPairing o (Bruschlinsky.cls u) (E.symm (curveClass c)) = _
    rw [hc, Bruschlinsky.loopPairing_cls, (Circle.representsLoop_iff _ _).1 (hg.map u),
      Bruschlinsky.degree_cls]
    rfl

/-- **Diagrams whose circles span.**  The winding numbers along the circles of a pointed diagram
generate those along all loops, as the proofs ask, exactly when the first homology group of the
diagram is trivial. -/
theorem isSpanned_iff (D : PointedDiagram) : D.IsSpanned ↔ Subsingleton (diagramHomology
    (fun i => (⟨D.lower i, D.isCurveFamily_lower.continuous i⟩ : C(Circle, D.Surface)))
    fun i => (⟨D.upper i, D.isCurveFamily_upper.continuous i⟩ : C(Circle, D.Surface))) := by
  have := D.isOfType.pathConnectedSpace
  obtain ⟨W, hW, hWc⟩ := exists_winding D.isOfType
  set a : Fin D.d → C(Circle, D.Surface) :=
    fun i => ⟨D.lower i, D.isCurveFamily_lower.continuous i⟩
  set b : Fin D.d → C(Circle, D.Surface) :=
    fun i => ⟨D.upper i, D.isCurveFamily_upper.continuous i⟩
  have hmem : ∀ k, curveClass (Sum.elim a b k) ∈
      AddSubgroup.closure (Set.range fun k => curveClass (Sum.elim a b k)) :=
    fun k => AddSubgroup.subset_closure ⟨k, rfl⟩
  constructor
  · intro h
    have htop : AddSubgroup.closure (Set.range fun k => curveClass (Sum.elim a b k)) = ⊤ := by
      refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
      obtain ⟨c, rfl⟩ := curveClass_surjective x
      obtain ⟨n, m, hnm⟩ := h.exists_degree_eq_sum c
      have hc : curveClass c = ∑ i, n i • curveClass (a i) + ∑ i, m i • curveClass (b i) := by
        refine hW (AddMonoidHom.ext fun α => ?_)
        obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective α
        simp only [map_add, map_sum, map_zsmul, AddMonoidHom.add_apply,
          AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, hWc, Bruschlinsky.degree_cls,
          smul_eq_mul]
        exact hnm u
      rw [hc]
      exact add_mem (sum_mem fun i _ => zsmul_mem (hmem (.inl i)) _)
        (sum_mem fun i _ => zsmul_mem (hmem (.inr i)) _)
    have h := QuotientAddGroup.subsingleton_quotient_top (G := H1 D.Surface)
    rwa [← htop] at h
  · intro h c
    have htop := QuotientAddGroup.addSubgroup_eq_top_of_subsingleton _ h
    have hc : curveClass c ∈
        AddSubgroup.closure (Set.range fun k => curveClass (Sum.elim a b k)) := by
      rw [htop]
      exact AddSubgroup.mem_top _
    suffices key : ∀ x ∈ AddSubgroup.closure (Set.range fun k => curveClass (Sum.elim a b k)),
        (W x).toIntLinearMap ∈
          windingSpan (Set.range (Set.range ∘ D.lower) ∪ Set.range (Set.range ∘ D.upper)) by
      convert key _ hc using 1
      exact LinearMap.ext fun α => (hWc c α).symm
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      have hk : (W (curveClass (Sum.elim a b k))).toIntLinearMap =
          Bruschlinsky.degree (Sum.elim a b k) := LinearMap.ext fun α => hWc _ α
      rw [hk]
      rcases k with i | i
      · exact degree_mem_windingSpan (D.lower_isSmoothEmbedding i).isEmbedding (Or.inl ⟨i, rfl⟩)
      · exact degree_mem_windingSpan (D.upper_isSmoothEmbedding i).isEmbedding (Or.inr ⟨i, rfl⟩)
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | neg x _ hx =>
      rw [map_neg]
      exact neg_mem hx

end Published2.Links.SpannedDiagram
