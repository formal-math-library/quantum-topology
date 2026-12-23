import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ReducedHomotopy
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.PushForward
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.RootPushForward
import Canon.Lemmas.LanglandsStatement.SpectralAction.RightAdjoints
import Canon.Lemmas.MainEquivalence.Covectors.ClosedFieldRoots
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwistedRetracts

/-!
# Delta crystals at points with a gerbe of square roots

Let a cut-out locus of a prestack in groupoids be the gerbe of square roots of a line on the point.
Pullback of crystals along a rational point of the locus has a left adjoint, the push-forward, and
the delta crystals at the point are the direct summands of rank one of the push-forward of the
structure crystal: those whose pullback to the point is the structure crystal.

## Main results

* `LanglandsStatement.areNaturallyEquivalent_dmodPullback_of_hom`: pullback along isomorphic points.
* `LanglandsStatement.isDeltaCrystal_iff_of_gerbe`: delta crystals.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat LanglandsTheory SatakeTheory Opposite
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)

namespace LanglandsStatement

variable {k : Type u} [Field k] {W : ClassicalPrestack k}

/-- **Pullback of crystals along isomorphic points** is the same. -/
theorem areNaturallyEquivalent_dmodPullback_of_hom [CharZero k]
    {i j : (affineSpacePrestack k 0).toBasedCategory ⥤ᵇ W.toBasedCategory}
    (m : i.obj (affineSpacePoint k 0) ⟶ j.obj (affineSpacePoint k 0)) :
    AreNaturallyEquivalent (dmodPullback i) (dmodPullback j) := by
  let P := affineSpacePrestack k 0
  have hsub (A : CommAlgCat.{u} k) :
      Subsingleton (W.p.obj (i.obj (affineSpacePoint k 0)) ⟶ A) :=
    (i.w_obj (affineSpacePoint k 0)).symm ▸ subsingleton_affineSpaceRing_zero_hom k A
  have hfrom {z w : P.obj} (f : z ⟶ w) : fromAffineSpacePoint z ≫ f = fromAffineSpacePoint w :=
    CategoryOfElements.ext _ _ _ ((subsingleton_affineSpaceRing_zero_hom k w.1).elim _ _)
  have hmap (F : P.toBasedCategory ⥤ᵇ W.toBasedCategory) {z w : P.obj} (f : z ⟶ w) :
      W.p.map (F.map f) = eqToHom (F.w_obj z) ≫ P.p.map f ≫ eqToHom (F.w_obj w).symm :=
    Functor.congr_hom F.w f
  choose η hη hη' using fun z => (W.existsUnique_factor (i.map (fromAffineSpacePoint z))
    (m ≫ j.map (fromAffineSpacePoint z)) (eqToHom ((i.w_obj z).trans (j.w_obj z).symm))
    ((hsub _).elim _ _)).exists
  refine LanglandsSpectral.areNaturallyEquivalent_dmodPullback_of_reduced (F := i) (G := j)
    (fun z _ => η z) (fun z _ => hη z) fun {z w} _ _ f =>
      (W.existsUnique_factor (i.map (fromAffineSpacePoint z)) (m ≫ j.map (fromAffineSpacePoint w))
        (W.p.map (η z ≫ j.map f)) ((hsub _).elim _ _)).unique ⟨?_, ?_⟩ ⟨rfl, ?_⟩
  · rw [W.p.map_comp, W.p.map_comp, hη, hη, hmap, hmap]
    simp
  · rw [← Category.assoc, ← i.map_comp, hfrom, hη']
  · rw [← Category.assoc, hη', Category.assoc, ← j.map_comp, hfrom]

variable [IsAlgClosed k] {S O : Set W.obj} {L : StackLine (affineSpacePrestack k 0)}
  (e : StackLine.Iso (StackLine.trivial (affineSpacePrestack k 0)) L)
  (Φ : (squareRootGerbe L).toBasedCategory ⥤ᵇ W.toBasedCategory)
  (hcov : ∀ b ∈ S, IsReduced (W.p.obj b) → ∃ z, Nonempty (Φ.obj z ⟶ b))

include hcov in
/-- The rational points of the locus are isomorphic to the trivial root. -/
theorem nonempty_hom_of_mem {c : W.obj} (hc : c ∈ S)
    (hk : Nonempty (W.p.obj c ≅ CommAlgCat.of k k)) :
    Nonempty (((sqrtSection e).comp Φ).obj (affineSpacePoint k 0) ⟶ c) := by
  obtain ⟨ε⟩ := hk
  let ε' := CommAlgCat.algEquivOfIso ε
  obtain ⟨z, ⟨m⟩⟩ := hcov c hc (isReduced_of_injective ε' ε'.injective)
  obtain ⟨z', χ, i, hχ⟩ := exists_pushforward (X := squareRootGerbe L) z
    (eqToHom (Φ.w_obj z).symm ≫ W.p.map m)
  obtain ⟨ψ, -⟩ := W.existsUnique_factor (Φ.map χ) m (eqToHom (Φ.w_obj z') ≫ i.hom) <| by
    have h : W.p.map (Φ.map χ) = eqToHom (Φ.w_obj z) ≫ (squareRootGerbe L).p.map χ ≫
      eqToHom (Φ.w_obj z').symm := Functor.congr_hom Φ.w χ
    rw [h]
    simp [hχ]
  obtain ⟨u, -⟩ := SatakeTheory.MainEquivalence.exists_squareRootPoint_hom
    ((sqrtSection e).obj (affineSpacePoint k 0)) z' (i ≪≫ ε) (fromAffineSpacePoint z'.point)
  exact ⟨Φ.map u ≫ ψ⟩

variable [CharZero k] (h : CutOut W S O)
  (hW : ∀ a : W.obj, IsReduced (W.p.obj a) →
    ∃ x : W.obj, Algebra.FiniteType k (W.p.obj x) ∧ Nonempty (x ⟶ a))
  (hX : HasIsomorphismAlgebras W)
  (hS : ∀ z, IsReduced ((squareRootGerbe L).p.obj z) → Φ.obj z ∈ S)
  (hff : ∀ z z' : (squareRootGerbe L).obj, IsReduced ((squareRootGerbe L).p.obj z') →
    Function.Bijective (Φ.map : (z ⟶ z') → (Φ.obj z ⟶ Φ.obj z')))
  (i : (affineSpacePrestack k 0).toBasedCategory ⥤ᵇ W.toBasedCategory)
  (hi : i.obj (affineSpacePoint k 0) ∈ S)

include e hcov h hW hX hS hff hi in
/-- **Delta crystals are the summands of rank one of the push-forward** of the structure crystal
from a rational point with a closed gerbe of square roots.  Pullback of crystals along the point has
a left adjoint, and for every left adjoint a crystal is a delta crystal at the point exactly when it
is a direct summand of the value of the left adjoint at the structure crystal and its pullback to
the point is the structure crystal. -/
theorem isDeltaCrystal_iff_of_gerbe :
    (∃ Λ, IsLeftAdjoint Λ (dmodPullback i)) ∧ ∀ Λ, IsLeftAdjoint Λ (dmodPullback i) → ∀ G,
      IsDeltaCrystal W (i.obj (affineSpacePoint k 0)) G ↔
        Nonempty (Retract (hoObj G)
          (hoObj (Λ.app _ (Prestack.structureSheaf (affineSpacePrestack k 0).deRham)))) ∧
        Nonempty (hoObj ((dmodPullback i).app _ G) ≅
          hoObj (Prestack.structureSheaf (affineSpacePrestack k 0).deRham)) := by
  let P := affineSpacePrestack k 0
  let b : W.obj := i.obj (affineSpacePoint k 0)
  let O₁ := Prestack.structureSheaf P.deRham
  have hk (F : P.toBasedCategory ⥤ᵇ W.toBasedCategory) :
      Nonempty (W.p.obj (F.obj (affineSpacePoint k 0)) ≅ CommAlgCat.of k k) :=
    nonempty_iso_affineSpaceRing_zero.map fun e => eqToIso (F.w_obj _) ≪≫ e
  have hred {c : W.obj} : Nonempty (W.p.obj c ≅ CommAlgCat.of k k) → IsReduced (W.p.obj c) :=
    fun ⟨ε⟩ => isReduced_of_injective (CommAlgCat.algEquivOfIso ε) (AlgEquiv.injective _)
  obtain ⟨m⟩ := nonempty_hom_of_mem e Φ hcov hi (hk i)
  have := isIso_of_rational W (hk _) (hk i) m
  have hsupp (G) : IsSupportedIn W G {c | Nonempty (b ≅ c)} ↔ G ∈ zeroCrystals W O := by
    refine SatakeTheory.MainEquivalence.isSupportedIn_iff_mem_zeroCrystals
      (Z := {c | Nonempty (b ≅ c)}) h hW hX (fun c ⟨j⟩ hc => ?_) fun c hc hc' => ?_
    · obtain ⟨t, ht⟩ := h b (hred (hk i))
      refine (ht c j.hom (hred hc)).1.2 fun x hx => ?_
      have h₀ := (ht b (𝟙 b) (hred (hk i))).1.1 hi x hx
      rw [W.p.map_id] at h₀
      exact (congrArg _ h₀).trans (map_zero _)
    · obtain ⟨n⟩ := nonempty_hom_of_mem e Φ hcov hc hc'
      have := isIso_of_rational W (hk _) hc' n
      exact ⟨c, ⟨(asIso m).symm ≪≫ asIso n⟩, ⟨Iso.refl c⟩⟩
  have hline {G} : (∀ y, IsSmoothQuasiFiniteChart W 0 y → Nonempty (deRhamPointObject W y ≅ b) →
      ValueIsLine W G y) ↔ Nonempty (hoObj ((dmodPullback i).app _ G) ≅ hoObj O₁) := by
    have hy := LanglandsTheory.isChart_affineSpaceChart (k := k) 0
    refine ⟨fun hd => nonempty_iso_of_valueIsLine hy ((SatakeTheory.valueIsLine_dmodPullback i).2
      (hd _ ⟨LanglandsTheory.algebra_dgPointsMap (deRhamMap i) _ ▸ hy.1, fun c _ => ?_⟩
        ⟨Iso.refl _⟩)) (LanglandsTheory.valueIsLine_structureSheaf _ hy), fun ⟨ε⟩ z hz ⟨j⟩ => ?_⟩
    · have : Subsingleton (W.p.obj b ⟶ W.p.obj c) :=
        (i.w_obj (affineSpacePoint k 0)).symm ▸ subsingleton_affineSpaceRing_zero_hom k _
      exact Finite.of_injective (β := W.p.obj b ⟶ W.p.obj c) Subtype.val Subtype.val_injective
    · let q := ClassicalPrestack.elementsProj P (coyoneda.obj (op (affineSpacePoint k 0)))
      exact SatakeTheory.valueIsLine_of_elements ((SatakeTheory.nonempty_elements_iso_iff i
        (affineSpacePoint k 0) (M := hoObj G)).1 ⟨(hoPullback q).mapIso ε ≪≫
          eqToIso (Prestack.mapHomotopyCategory_structureSheaf (deRhamMap q))⟩) hz j.inv
  have hqW := Prestack.quasicategory_qcoh W.deRham
  have hqP := Prestack.quasicategory_qcoh P.deRham
  have hqL := Prestack.quasicategory_qcoh (squareRootGerbe L).deRham
  obtain ⟨J, hJ, hJff, himg⟩ := h.exists_isLeftAdjoint_dmodPullback Φ hS hff hcov
  obtain ⟨Λ₀, hΛ₀⟩ := exists_isLeftAdjoint_dmodPullback_sqrtSection e
  have hnat := areNaturallyEquivalent_dmodPullback_of_hom m
  rw [dmodPullback_comp_eq] at hnat
  have hΛ₁ : IsLeftAdjoint (Λ₀ ≫ J) (dmodPullback i) := (IsLeftAdjoint.comp_iff hΛ₀ hJ).2 hnat
  refine ⟨⟨_, hΛ₁⟩, fun Λ hΛ G => ?_⟩
  obtain ⟨a, ha⟩ := hΛ.exists_isInvertibleEdge_app hΛ₁ O₁
  let α : hoObj (Λ.app _ O₁) ≅ hoObj (J.app _ (Λ₀.app _ O₁)) :=
    @asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class a).1 ha)
  refine ⟨fun hd => ⟨?_, hline.1 hd.2.2⟩, fun ⟨⟨r⟩, hG⟩ => ⟨hk i, (hsupp G).2 ?_, hline.2 hG⟩⟩
  · obtain ⟨ε⟩ := hline.1 hd.2.2
    obtain ⟨ν⟩ := hnat.nonempty_iso_hoFunctor
    let F := (dmodPullback Φ).app _ G
    let s : hoObj ((dmodPullback (sqrtSection e)).app _ F) ≅ hoObj O₁ := ν.app (hoObj G) ≪≫ ε
    obtain ⟨r⟩ := nonempty_retract_sqrtSection e hΛ₀ F
    obtain ⟨c, hc⟩ := hJ.exists_edge_app_of_mem_essentialImage hJ hJff
      ((himg G).2 ((hsupp G).1 hd.2.1)) (v := F) ⟨Iso.refl _⟩
    let γ : hoObj (J.app _ F) ≅ hoObj G :=
      @asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class c).1 hc)
    exact ⟨((Retract.ofIso γ.symm).trans (r.map (hoFunctor.map J).toFunctor)).trans
      (Retract.ofIso ((hoFunctor.map J).toFunctor.mapIso
        ((hoFunctor.map Λ₀).toFunctor.mapIso s) ≪≫ α.symm))⟩
  · have h₀ : J.app _ (Λ₀.app _ O₁) ∈ zeroCrystals W O :=
      (himg _).1 ((vertex_mem_fullSubcomplex_iff _).2 ⟨_, Edge.id _, isInvertibleEdge_id _⟩)
    have r' := r.trans (Retract.ofIso α)
    exact (OneLabel.mem_zeroCrystals_iff (M := hoObj G)).2 <| OneLabel.ZeroOver.of_retract
      ((OneLabel.mem_zeroCrystals_iff (M := hoObj (J.app _ (Λ₀.app _ O₁)))).1 h₀)
        ⟨r'.i, r'.r, r'.retract⟩

end LanglandsStatement

end
