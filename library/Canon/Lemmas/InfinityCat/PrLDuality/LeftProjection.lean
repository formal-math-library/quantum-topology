import Canon.Lemmas.InfinityCat.PrLDuality.AdjointCategory
import Canon.Lemmas.InfinityCat.PrLDuality.CounitAdjunction
import Canon.Lemmas.InfinityCat.PrLDuality.MateExtension

/-!
# Adjoint pairs are determined by their left adjoints

The projection of adjoint pairs to their left adjoints lifts against all monomorphisms: a family of
cocontinuous functors has a family of right adjoints with a mate, and these extend from simplicial
subsets of the parameters with all the vertices.  That right adjoints of cocontinuous functors are
accessible and preserve small limits is a hypothesis.

## Main results

* `InfinityCat.exists_adjointFamily_left_eq`, `InfinityCat.exists_adjointFamily_extension`.
* `InfinityCat.AdjointObj.rlp_monomorphisms_leftMap`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y : PresentableObj.{w, u}} {K : SSet.{u}}

/-- A family of cocontinuous functors is the family of left adjoints of an adjoint family. -/
theorem exists_adjointFamily_left_eq
    (hR : ∀ (f : (⟨X.carrier, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Y.carrier, inferInstance⟩) g,
      Nonempty (InfinityCat.Adjunction f g) → PreservesSmallColimits.{w} f.hom →
        IsRightMap.{w} g.hom)
    (F : X.carrier ⊗ K ⟶ Y.carrier) (hF : IsInvertibleFamily F)
    (hFc : ∀ k, PreservesSmallColimits.{w} (memberAt F k)) :
    ∃ a : AdjointFamily X Y K, a.left = F := by
  have hex : ∀ k, HasTerminalArrows (memberAt F k) := fun k =>
    hasTerminalArrows_of_preservesSmallColimits X.isPresentable Y.isPresentable (hFc k)
  obtain ⟨G, ε, hG⟩ := exists_isCounitFamily hF hex
  obtain ⟨ψ, hψ, -⟩ := exists_isMate hG
  obtain ⟨η, -, -, hη⟩ := hG.exists_unit hF
  exact ⟨{ left := F, right := G, mate := ψ, left_invertible := hF, left_cocontinuous := hFc
           right_invertible := hG.isInvertibleFamily hF hex
           right_isRightMap := fun k => hR _ _ ⟨(hη k).choose⟩ (hFc k)
           isMate := hψ }, rfl⟩

/-- An adjoint family over a simplicial subset with all the vertices extends to any extension of
its family of left adjoints. -/
theorem exists_adjointFamily_extension (B : K.Subcomplex) (hB : ∀ k, k ∈ B.obj (op ⦋0⦌))
    (a : AdjointFamily X Y (B : SSet.{u})) (F : X.carrier ⊗ K ⟶ Y.carrier)
    (hF : IsInvertibleFamily F) (haF : (X.carrier ◁ B.ι) ≫ F = a.left) :
    ∃ b : AdjointFamily X Y K, b.left = F ∧ b.restrict B.ι = a := by
  let A : (Y.carrier ⊗ K : SSet.{u}).Subcomplex := B.preimage (snd Y.carrier K)
  let j : (A : SSet.{u}) ⟶ Y.carrier ⊗ (B : SSet.{u}) :=
    lift (A.ι ≫ fst Y.carrier K) (B.fromPreimage (snd Y.carrier K))
  have hj : j ≫ (Y.carrier ◁ B.ι) = A.ι := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
      rfl
  let i : Y.carrier ⊗ (B : SSet.{u}) ⟶ (A : SSet.{u}) := Subcomplex.lift (Y.carrier ◁ B.ι) (by
    rintro d _ ⟨y, rfl⟩
    exact y.2.2)
  have hi : i ≫ A.ι = Y.carrier ◁ B.ι := rfl
  have hij : i ≫ j = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← Category.assoc, hi, whiskerLeft_fst, Category.id_comp]
    · rw [← cancel_mono B.ι]
      rfl
  have hFc : ∀ k, PreservesSmallColimits.{w} (memberAt F k) := fun k => by
    have h := a.left_cocontinuous ⟨k, hB k⟩
    rw [← haF] at h
    exact memberAt_restrict F B.ι ⟨k, hB k⟩ ▸ h
  have hex : ∀ k, HasTerminalArrows (memberAt F k) := fun k =>
    hasTerminalArrows_of_preservesSmallColimits X.isPresentable Y.isPresentable (hFc k)
  have hc := a.isMate.isCounitFamily
  obtain ⟨G, ε, hG, hGA, hεA⟩ := exists_isCounitFamily_extension hF A (fun x => hB x.2)
    (j ≫ a.right) ((j ▷ Δ[1]) ≫ (arrowsTo.idArrow a.right ▷ Δ[1]) ≫ a.mate)
    (by
      rw [ι₀_comp_assoc, hc.start, ← haF, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ F) ?_
      rw [Category.assoc, lift_whiskerLeft, comp_lift, ← hj]
      simp only [Category.assoc, whiskerLeft_snd])
    (by rw [ι₁_comp_assoc, hc.finish, lift_fst])
    fun x => by
      have e : memberAt a.left (j.app _ x).2 = memberAt F x.1.2 := by
        rw [← haF, memberAt_restrict]
        rfl
      rw [homotopyTrace_whiskerRight, ← e]
      exact hc.terminal (j.app _ x)
  have hA : j ≫ a.right = A.ι ≫ G := hGA.symm
  have hε' : (arrowsTo.idArrow (A.ι ≫ G) ▷ Δ[1]) ≫ (arrowsTo.map j hA ▷ Δ[1]) ≫ a.mate =
      (A.ι ▷ Δ[1]) ≫ ε := by
    rw [← comp_whiskerRight_assoc, arrowsTo.idArrow_map, hεA, comp_whiskerRight_assoc]
  obtain ⟨ψ, hψ, hψA, -⟩ := exists_isMate_extension hG A
    ((arrowsTo.map j hA ▷ Δ[1]) ≫ a.mate)
    (by
      rw [ι₀_comp_assoc, a.isMate.start, ← haF, ← Category.assoc, ← Category.assoc,
        ← Category.assoc]
      refine congrArg (· ≫ F) ?_
      simp only [Category.assoc, lift_whiskerLeft, comp_lift, arrowsTo.map_source]
      refine congrArg (lift _) ?_
      rw [← Category.assoc (arrowsTo.map j hA), arrowsTo.map_base, ← hj]
      simp only [Category.assoc, whiskerLeft_snd])
    (by
      rw [ι₁_comp_assoc, a.isMate.finish, ← Category.assoc, arrowsTo.map_base, Category.assoc,
        lift_fst])
    hε'
  have hGB : (Y.carrier ◁ B.ι) ≫ G = a.right := by
    rw [← hi, Category.assoc, hGA, ← Category.assoc, hij, Category.id_comp]
  refine ⟨{ left := F, right := G, mate := ψ, left_invertible := hF, left_cocontinuous := hFc
            right_invertible := hG.isInvertibleFamily hF hex
            right_isRightMap := fun k => ?_, isMate := hψ }, rfl, ?_⟩
  · have h := a.right_isRightMap ⟨k, hB k⟩
    rw [← hGB] at h
    exact memberAt_restrict G B.ι ⟨k, hB k⟩ ▸ h
  · refine AdjointFamily.ext' haF hGB fun T s t hb hh => ?_
    refine (comp_whiskerRight_assoc s _ Δ[1] ψ).symm.trans ?_
    have hiG : i ≫ A.ι ≫ G = (Y.carrier ◁ B.ι) ≫ G := by rw [← Category.assoc, hi]
    have hs : s ≫ arrowsTo.map (Y.carrier ◁ B.ι) rfl =
        (s ≫ arrowsTo.map i hiG) ≫ arrowsTo.map A.ι rfl := by
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (s ≫ ·) (Eq.trans ?_ (arrowsTo.map_comp_map _ _ _ _
        (show (i ≫ A.ι) ≫ G = (Y.carrier ◁ B.ι) ≫ G by rw [hi])).symm)
      rfl
    refine (congrArg (fun q => (q ▷ Δ[1]) ≫ ψ) hs).trans ((comp_whiskerRight_assoc _ _ _ ψ).trans
      ((congrArg (_ ≫ ·) hψA).trans ((comp_whiskerRight_assoc _ _ _ a.mate).symm.trans
        (congrArg (fun q => (q ▷ Δ[1]) ≫ a.mate) (arrowsTo.hom_ext ?_ ?_)))))
    · exact (comp_map_base _ _ _).trans ((congrArg (· ≫ j) (comp_map_base s _ _)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hij).trans
          ((Category.comp_id _).trans hb))))
    · exact (arrowsTo.homotopy_comp_map _ _ _).trans
        ((arrowsTo.homotopy_comp_map _ _ s).trans hh)

open TwoCells (funSimplex funSimplex_injective exists_funSimplex_eq)

/-- The projection to the left adjoints lifts against all monomorphisms. -/
theorem AdjointObj.rlp_monomorphisms_leftMap {X₀ Y₀ : PresentableObj.{w, u}}
    (hR : ∀ (f : (⟨X₀.carrier, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Y₀.carrier, inferInstance⟩) g,
      Nonempty (InfinityCat.Adjunction f g) → PreservesSmallColimits.{w} f.hom →
        IsRightMap.{w} g.hom) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (AdjointObj.leftMap.{w, u} X₀ Y₀) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {θ τ} sq => ?_⟩
  obtain ⟨a, rfl⟩ := AdjointFamily.exists_toMap_eq θ
  obtain ⟨F, hFτ⟩ := exists_funSimplex_eq (SSet.yonedaEquiv τ).1
  obtain ⟨hF, hFc⟩ := (funSimplex_mem_inf_iff _ F).1 (hFτ ▸ (SSet.yonedaEquiv τ).2)
  have hleft : ∀ b : AdjointFamily X₀ Y₀ Δ[n], b.left = F →
      b.toMap ≫ AdjointObj.leftMap X₀ Y₀ = τ := fun b hb => by
    refine SSet.yonedaEquiv.injective (Subtype.ext ?_)
    rw [SSet.yonedaEquiv_comp]
    refine Eq.trans ?_ hFτ
    refine congrArg funSimplex ?_
    rw [← hb]
    exact congrArg AdjointFamily.left (AdjointFamily.toMap_app_top ⦋n⦌ b)
  rcases n with _ | n
  · obtain ⟨b, hb⟩ := exists_adjointFamily_left_eq hR F hF hFc
    have he : ∀ d, IsEmpty (((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj d) :=
      fun d => ⟨fun x => by
        have := x.2
        simp [boundary_zero] at this⟩
    exact ⟨⟨{ l := b.toMap
              fac_left := NatTrans.ext (funext fun d =>
                ConcreteCategory.hom_ext _ _ fun x => (he d).elim x)
              fac_right := hleft b hb }⟩⟩
  · have haF : (X₀.carrier ◁ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) ≫ F = a.left := by
      refine family_ext_simplices fun d x => funSimplex_injective ?_
      have h := congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) x)
      change funSimplex _ = funSimplex ((X₀.carrier ◁ SSet.yonedaEquiv.symm x) ≫ a.left)
      refine Eq.trans ?_ h.symm
      have e1 : (SSet.yonedaEquiv.symm x : SSet.stdSimplex.obj d.unop ⟶ _) ≫
          (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι =
            SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x.1) := by
        refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_map,
          Equiv.symm_apply_apply]
        rfl
      rw [← whiskerLeft_comp_assoc, e1]
      refine (map_funSimplex (SSet.stdSimplex.objEquiv x.1) F).symm.trans ?_
      rw [hFτ]
      refine Eq.symm ?_
      exact congrArg Subtype.val (ConcreteCategory.congr_hom
        (NatTrans.congr_app (SSet.yonedaEquiv.symm_apply_apply τ) d) x.1).symm
    obtain ⟨b, hb, hba⟩ := exists_adjointFamily_extension _
      (fun k => by simp [boundary_obj_eq_univ]) a F hF haF
    exact ⟨⟨{ l := b.toMap
              fac_left := by rw [← AdjointFamily.toMap_restrict, hba]
              fac_right := hleft b hb }⟩⟩

end InfinityCat
