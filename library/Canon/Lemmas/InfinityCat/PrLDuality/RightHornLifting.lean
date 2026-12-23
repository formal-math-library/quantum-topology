import Canon.Lemmas.InfinityCat.Filtered.SolvableTotals
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.PrLDuality.CounitTransport
import Canon.Lemmas.InfinityCat.PrLDuality.MateExtension
import Canon.Lemmas.InfinityCat.PrLDuality.RightMaps
import Canon.Lemmas.InfinityCat.PrLDuality.RightProjection

/-!
# Horns of adjoint pairs over their right adjoints

An adjoint family moves along an invertible homotopy of its right adjoints.  So the projection of
adjoint pairs to their right adjoints is a Kan fibration: the horn extends to an adjoint family
over the projection to left adjoints, and its right adjoints are homotopic relative to the horn
to the given ones.

## Main results

* `InfinityCat.exists_adjointFamily_right_of_homotopy`.
* `InfinityCat.AdjointObj.fibration_rightMap`.

See more: Lurie, *Higher topos theory*, Proposition 5.2.6.2.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace InfinityCat

variable {X Y : PresentableObj.{w, u}} {K : SSet.{u}}

/-- An adjoint family moves along an invertible homotopy of the right adjoints that is constant
over a simplicial subset of the parameters, without changing there. -/
theorem exists_adjointFamily_right_of_homotopy (b : AdjointFamily X Y K) (B : K.Subcomplex)
    (G : Y.carrier ⊗ K ⟶ X.carrier) (hG : IsInvertibleFamily G)
    (hGr : ∀ k, IsRightMap.{w} (memberAt G k))
    (H : (Y.carrier ⊗ K) ⊗ Δ[1] ⟶ X.carrier) (hH₀ : ι₀ ≫ H = b.right) (hH₁ : ι₁ ≫ H = G)
    (hHB : ((Y.carrier ◁ B.ι) ▷ Δ[1]) ≫ H = fst _ _ ≫ (Y.carrier ◁ B.ι) ≫ b.right)
    (hinv : ∀ z, X.carrier.IsInvertibleEdge (homotopyTrace H z)) :
    ∃ c : AdjointFamily X Y K, c.right = G ∧ c.restrict B.ι = b.restrict B.ι := by
  let A : (Y.carrier ⊗ K : SSet.{u}).Subcomplex := B.preimage (snd Y.carrier K)
  let j : (A : SSet.{u}) ⟶ Y.carrier ⊗ (B : SSet.{u}) :=
    lift (A.ι ≫ fst Y.carrier K) (B.fromPreimage (snd Y.carrier K))
  have hj : j ≫ (Y.carrier ◁ B.ι) = A.ι := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
      rfl
  have hHA : (A.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ A.ι ≫ b.right := by
    rw [← hj, comp_whiskerRight_assoc, hHB, whiskerRight_fst_assoc, ← Category.assoc j]
  have hA : A.ι ≫ b.right = A.ι ≫ G := by
    have h := congrArg (ι₁ ≫ ·) hHA
    simp only [ι₁_comp_assoc, ι₁_fst_assoc, hH₁] at h
    exact h.symm
  have hex : ∀ k, HasTerminalArrows (memberAt b.left k) := fun k =>
    hasTerminalArrows_of_preservesSmallColimits X.isPresentable Y.isPresentable
      (b.left_cocontinuous k)
  obtain ⟨ε, hε, hεA⟩ :=
    b.isMate.isCounitFamily.exists_of_homotopy hex G H hH₀ hH₁ A hHA hinv
  obtain ⟨ψ, hψ, hψA, -⟩ := exists_isMate_extension hε A
    ((arrowsTo.map A.ι hA ▷ Δ[1]) ≫ b.mate)
    (by
      rw [ι₀_comp_assoc, b.isMate.start, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ b.left) ?_
      rw [comp_lift, arrowsTo.map_source, ← Category.assoc (arrowsTo.map A.ι hA),
        arrowsTo.map_base, Category.assoc])
    (by
      rw [ι₁_comp_assoc, b.isMate.finish, ← Category.assoc, arrowsTo.map_base, Category.assoc])
    (by rw [← comp_whiskerRight_assoc, arrowsTo.idArrow_map, comp_whiskerRight_assoc, hεA])
  have hGB : (Y.carrier ◁ B.ι) ≫ G = (Y.carrier ◁ B.ι) ≫ b.right := by
    have h := congrArg (ι₁ ≫ ·) hHB
    simp only [ι₁_comp_assoc, ι₁_fst_assoc, hH₁] at h
    exact h
  refine ⟨{ left := b.left, right := G, mate := ψ, left_invertible := b.left_invertible
            left_cocontinuous := b.left_cocontinuous, right_invertible := hG
            right_isRightMap := hGr, isMate := hψ }, rfl,
    AdjointFamily.ext' rfl hGB fun T s t hb hh => ?_⟩
  let i : Y.carrier ⊗ (B : SSet.{u}) ⟶ (A : SSet.{u}) := Subcomplex.lift (Y.carrier ◁ B.ι) (by
    rintro d _ ⟨y, rfl⟩
    exact y.2.2)
  have hi : i ≫ A.ι = Y.carrier ◁ B.ι := rfl
  have hiG : i ≫ A.ι ≫ G = (Y.carrier ◁ B.ι) ≫ G := by rw [← Category.assoc, hi]
  have hs : s ≫ arrowsTo.map (Y.carrier ◁ B.ι) rfl =
      (s ≫ arrowsTo.map i hiG) ≫ arrowsTo.map A.ι rfl := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (s ≫ ·) (Eq.trans ?_ (arrowsTo.map_comp_map _ _ _ _
      (show (i ≫ A.ι) ≫ G = (Y.carrier ◁ B.ι) ≫ G by rw [hi])).symm)
    rfl
  refine ((comp_whiskerRight_assoc s _ Δ[1] ψ).symm.trans
    (congrArg (fun q => (q ▷ Δ[1]) ≫ ψ) hs)).trans ?_
  refine (comp_whiskerRight_assoc _ _ _ ψ).trans ((congrArg (_ ≫ ·) hψA).trans ?_)
  refine (comp_whiskerRight_assoc _ _ _ b.mate).symm.trans (Eq.trans ?_
    (comp_whiskerRight_assoc t _ Δ[1] b.mate))
  refine congrArg (fun q => (q ▷ Δ[1]) ≫ b.mate) (arrowsTo.hom_ext ?_ ?_)
  · exact (comp_map_base _ _ _).trans ((congrArg (· ≫ A.ι) (comp_map_base s _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi).trans
        ((congrArg (· ≫ _) hb).trans (comp_map_base t _ _).symm))))
  · exact (arrowsTo.homotopy_comp_map _ _ _).trans ((arrowsTo.homotopy_comp_map _ _ s).trans
      (hh.trans (arrowsTo.homotopy_comp_map _ _ t).symm))

/-- Two maps to a Kan complex from the target of an anodyne extension that agree on its source
are homotopic relative to it. -/
theorem exists_homotopy_rel_of_anodyne {A T R : SSet.{u}} [KanComplex R] {η : A ⟶ T}
    (hη : anodyneExtensions η) (f g : T ⟶ R) (h : η ≫ f = η ≫ g) :
    ∃ G : T ⊗ Δ[1] ⟶ R, ι₀ ≫ G = f ∧ ι₁ ≫ G = g ∧ η ▷ Δ[1] ≫ G = fst _ _ ≫ η ≫ f := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) η
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let e : T ⊗ (∂Δ[1] : SSet.{u}) ⟶ R :=
    (β_ _ _).hom ≫ HigherCat.boundaryOneTensorDesc f g
  have he₀ : Eventual.endIncl T 0 ≫ e = f := by
    ext n x
    exact (if_pos rfl : (if (0 : Fin 2) = 0 then f.app n x else g.app n x) = _)
  have he₁ : Eventual.endIncl T 1 ≫ e = g := by
    ext n x
    exact (if_neg (by decide) : (if (1 : Fin 2) = 0 then f.app n x else g.app n x) = _)
  have w : η ▷ (∂Δ[1] : SSet.{u}) ≫ e = A ◁ ∂Δ[1].ι ≫ fst _ _ ≫ η ≫ f := by
    refine Eventual.ends_hom_ext' fun ε => ?_
    fin_cases ε
    · exact (congrArg (η ≫ ·) he₀)
    · exact (congrArg (η ≫ ·) he₁).trans h.symm
  obtain ⟨G, hG⟩ := HigherCat.exists_extension_of_anodyneExtensions
    (anodyneExtensions_pushoutObjObjι' sq hη) (sq.isPushout.desc e _ w)
  have hl : T ◁ ∂Δ[1].ι ≫ G = e := by
    have h' := congrArg (sq.inl ≫ ·) hG
    simp only [Functor.PushoutObjObj.inl_ι_assoc] at h'
    exact h'.trans (sq.isPushout.inl_desc _ _ _)
  refine ⟨G, (congrArg (Eventual.endIncl T 0 ≫ ·) hl).trans he₀,
    (congrArg (Eventual.endIncl T 1 ≫ ·) hl).trans he₁, ?_⟩
  have h' := congrArg (sq.inr ≫ ·) hG
  simp only [Functor.PushoutObjObj.inr_ι_assoc] at h'
  exact h'.trans (sq.isPushout.inr_desc _ _ _)

namespace AdjointObj

/-- The projection of adjoint pairs to their right adjoints is a Kan fibration. -/
theorem fibration_rightMap {U V : PresentableObj.{w, u}}
    [KanComplex (PresentableObj.mappingSpace.{w, u} U V : SSet.{u})]
    [KanComplex (PresentableObjR.mappingSpace.{w, u} V U : SSet.{u})] :
    Fibration (rightMap.{w, u} U V) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ i hi
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {θ τ} sq => ?_⟩
  let S : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, k]
  have hS : anodyneExtensions S.ι := anodyneExtensions.horn_ι k
  obtain ⟨τL, hτL⟩ := HigherCat.exists_extension_of_anodyneExtensions hS (θ ≫ leftMap U V)
  have := rlp_leftMap U V S.ι (MorphismProperty.monomorphisms.infer_property _)
  have sqL : CommSq θ S.ι (leftMap U V) τL := ⟨hτL.symm⟩
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, S.ι ≫ θ₀ = θ := ⟨sqL.lift, sqL.fac_left⟩
  obtain ⟨b, hb⟩ := AdjointFamily.exists_toMap_eq θ₀
  obtain ⟨G, hG, hGr, hGτ⟩ := exists_toComponentsUnion_eq (C := V.carrier) (D := U.carrier) τ
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦS⟩ := exists_homotopy_rel_of_anodyne hS (θ₀ ≫ rightMap U V) τ
    (by rw [reassoc_of% hθ₀]; exact sq.w)
  obtain ⟨Ψ, hΨ, hΨr, hΨΦ⟩ := exists_toComponentsUnion_eq (C := V.carrier) (D := U.carrier) Φ
  have key : ∀ {L : SSet.{u}} (φ : L ⟶ Δ[n + 1] ⊗ Δ[1]) (F : V.carrier ⊗ L ⟶ U.carrier)
      (hF : IsInvertibleFamily F) (hF' : ∀ l, IsRightMap.{w} (memberAt F l)),
      φ ≫ Φ = toComponentsUnion F hF hF' → (V.carrier ◁ φ) ≫ Ψ = F := fun φ F hF hF' h => by
    refine eq_of_toComponentsUnion_eq (hF := isInvertibleFamily_restrict hΨ φ)
      (hP := fun l => (memberAt_restrict Ψ φ l).symm ▸ hΨr _) (Eq.trans ?_ h)
    rw [← hΨΦ]
    exact (comp_toComponentsUnion (F := Ψ) (hF := hΨ) (hP := hΨr) φ rfl).symm
  let H : (V.carrier ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ U.carrier := (α_ _ _ _).hom ≫ Ψ
  have hH₀ : ι₀ ≫ H = b.right :=
    ((Category.assoc _ _ _).symm).trans (key ι₀ _ _ b.right_isRightMap
      (hΦ₀.trans ((congrArg (· ≫ rightMap U V) hb).symm.trans (toMap_rightMap b))))
  have hH₁ : ι₁ ≫ H = G :=
    ((Category.assoc _ _ _).symm).trans (key ι₁ _ hG hGr (hΦ₁.trans hGτ.symm))
  have hHS : ((V.carrier ◁ S.ι) ▷ Δ[1]) ≫ H = fst _ _ ≫ (V.carrier ◁ S.ι) ≫ b.right := by
    refine (associator_naturality_middle_assoc V.carrier S.ι Δ[1] Ψ).trans ?_
    have h := key (S.ι ▷ Δ[1]) ((V.carrier ◁ (fst _ _ ≫ S.ι)) ≫ b.right)
      (isInvertibleFamily_restrict b.right_invertible _)
      (fun l => (memberAt_restrict b.right _ l).symm ▸ b.right_isRightMap _)
      (hΦS.trans ?_)
    · rw [h, ← Category.assoc]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ b.right) rfl
    · refine Eq.trans ?_ (comp_toComponentsUnion (F := b.right) (hF := b.right_invertible)
        (hP := b.right_isRightMap) _ rfl)
      rw [← toMap_rightMap b, hb]
      exact (Category.assoc _ _ _).symm
  have hinv : ∀ z, U.carrier.IsInvertibleEdge (homotopyTrace H z) := fun z => by
    rw [homotopyTrace_eq_app]
    exact hΨ z.1 _
  obtain ⟨c, hc, hcS⟩ := exists_adjointFamily_right_of_homotopy b S G hG hGr H hH₀ hH₁ hHS hinv
  refine ⟨⟨{ l := c.toMap, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← hθ₀, ← hb, ← AdjointFamily.toMap_restrict, ← AdjointFamily.toMap_restrict, hcS]
  · rw [toMap_rightMap c, toComponentsUnion_congr hc (hF' := hG) (hP' := hGr)]
    exact hGτ

end AdjointObj

end InfinityCat
