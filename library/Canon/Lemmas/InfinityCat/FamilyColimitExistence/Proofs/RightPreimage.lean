import Canon.Bridge.Proofs.InfinityCat.PrLimits.ModelCospan
import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.PrLLimits.InvertiblePart
import Canon.Lemmas.InfinityCat.PrRLimits.PullbackPresentable

/-!
# Preimages of replete presentable subcategories along right adjoints

Let `E : X ⟶ A` be a morphism of `PrR` and `Q` a set of objects of `A` closed under equivalence
whose full subcategory is presentable, with inclusion in `PrR`.  Then the full subcategory of the
objects of `X` sent into `Q` is presentable and its inclusion is in `PrR`: it is a pullback of
right adjoints (Lurie, *Higher topos theory*, Theorem 5.5.3.18).

## Main results

* `InfinityCat.isEquivalence_lift_of_isPullback`: equivalences over a base pull back to
  equivalences.
* `InfinityCat.exists_isPresentable_preimage`: the preimage.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section BaseChange

variable {A T N M P P' : SSet.{u}} {r : T ⟶ A} {j : M ⟶ A} {j' : N ⟶ A} {F : M ⟶ N}
  {a : P ⟶ T} {b : P ⟶ M} {a' : P' ⟶ T} {b' : P' ⟶ N}

/-- A homotopy over the base, pulled back to a fibre product. -/
theorem exists_invertible_pullback_homotopy [Quasicategory T] (hj : IsIsofibration j)
    (sq : IsPullback a b r j) {K : SSet.{u}} (c : K ⟶ T) (m : K ⟶ M)
    (hcm : c ≫ r = m ≫ j) (H : M ⊗ Δ[1] ⟶ M) (hHj : H ≫ j = fst M Δ[1] ≫ j)
    (hH : IsInvertibleTransformation H) (f g : K ⟶ P) (hfa : f ≫ a = c) (hga : g ≫ a = c)
    (hfb : f ≫ b = m ≫ ι₀ ≫ H) (hgb : g ≫ b = m ≫ ι₁ ≫ H) :
    AreNaturallyEquivalent f g := by
  obtain ⟨hM, hA, hji, -⟩ := id hj
  let h : K ⊗ Δ[1] ⟶ P := sq.lift (fst K Δ[1] ≫ c) (m ▷ Δ[1] ≫ H)
    (by rw [Category.assoc, Category.assoc, hHj, whiskerRight_fst_assoc, hcm])
  refine ⟨h, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, fun k => ?_⟩
  · rw [Category.assoc, sq.lift_fst, ι₀_fst_assoc, hfa]
  · rw [Category.assoc, sq.lift_snd, ι₀_comp_assoc, hfb]
  · rw [Category.assoc, sq.lift_fst, ι₁_fst_assoc, hga]
  · rw [Category.assoc, sq.lift_snd, ι₁_comp_assoc, hgb]
  · refine IsInvertibleEdge.of_isPullback hji sq (Edge.mk' _)
      (isInvertibleEdge_of_edge_eq (f := Edge.id (c.app _ k)) ?_ (isInvertibleEdge_id _))
      (isInvertibleEdge_of_edge_eq ?_ (hH.restrict m k))
    · change _ = a.app _ (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst]
      exact (component_fst_comp c k).symm
    · change SSet.yonedaEquiv _ = b.app _ (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_snd]

/-- **Equivalences over a base pull back to equivalences**: for an equivalence of isofibrations
over `A` the comparison of their pullbacks along an isofibration is an equivalence. -/
theorem isEquivalence_lift_of_isPullback (hr : IsIsofibration r) (hj : IsIsofibration j)
    (hj' : IsIsofibration j') (hF : IsEquivalence F) (hFj : F ≫ j' = j) (sq : IsPullback a b r j)
    (sq' : IsPullback a' b' r j') :
    IsEquivalence (sq'.lift a (b ≫ F) (by rw [Category.assoc, hFj, sq.w])) := by
  have := hr.1
  have := hj'.2.2.1
  obtain ⟨G, H, K, hG, ⟨hH₀, hH₁, hHj, hH⟩, ⟨hK₀, hK₁, hKj, hK⟩⟩ :=
    hF.exists_inverse_over_isofibration hj hFj
  let φ : P ⟶ P' := sq'.lift a (b ≫ F) (by rw [Category.assoc, hFj, sq.w])
  let ψ : P' ⟶ P := sq.lift a' (b' ≫ G) (by rw [Category.assoc, hG, sq'.w])
  have hP : Quasicategory P := (hj.of_isPullback sq.flip).1
  have hP' : Quasicategory P' := (hj'.of_isPullback sq'.flip).1
  refine ⟨hP, hP', ψ, AreNaturallyEquivalent.symm ?_, ?_⟩
  · refine exists_invertible_pullback_homotopy hj sq a b sq.w H hHj hH _ _ ?_
      (Category.id_comp _) ?_ ?_
    · rw [Category.assoc, sq.lift_fst, sq'.lift_fst]
    · rw [Category.assoc, sq.lift_snd, sq'.lift_snd_assoc, hH₀, Category.assoc]
    · rw [hH₁, Category.comp_id, Category.id_comp]
  · refine exists_invertible_pullback_homotopy hj' sq' a' b' sq'.w K hKj hK _ _ ?_
      (Category.id_comp _) ?_ ?_
    · rw [Category.assoc, sq'.lift_fst, sq.lift_fst]
    · rw [Category.assoc, sq'.lift_snd, sq.lift_snd_assoc, hK₀, Category.assoc]
    · rw [hK₁, Category.comp_id, Category.id_comp]

end BaseChange

variable {X A : SSet.{u}} [Quasicategory X] [Quasicategory A] {E : X ⟶ A} {Q : Set (A _⦋0⦌)}

/-- **The preimage of a replete presentable subcategory along a right adjoint is presentable.** -/
theorem exists_isPresentable_preimage (hX : IsPresentable.{w} X) (hA : IsPresentable.{w} A)
    (hE : IsRightMap.{w} E) (hQ : ∀ {x y : A _⦋0⦌} (e : Edge x y), IsInvertibleEdge e → x ∈ Q →
      y ∈ Q) (hC : IsPresentable.{w} (fullSubcomplex A Q : SSet.{u}))
    (hj : IsRightMap.{w} (fullSubcomplex A Q).ι) :
    IsPresentable.{w} (fullSubcomplex X (E.app _ ⁻¹' Q) : SSet.{u}) ∧
      IsRightMap.{w} (fullSubcomplex X (E.app _ ⁻¹' Q)).ι := by
  have hji : IsIsofibration (fullSubcomplex A Q).ι := by
    simpa using (show IsIsofibration (𝟙 A) from ⟨inferInstance, inferInstance, inferInstance,
      fun _ _ f hf => ⟨_, f, hf, rfl⟩⟩).comp_fullSubcomplex_ι hQ
  have hQ' : ∀ x y (g : Edge x y), IsInvertibleEdge g → y ∈ Q → x ∈ Q := fun x y g hg hy => by
    obtain ⟨I⟩ := hg.nonempty_invStruct
    exact hQ I.inv (isInvertibleEdge_of_invStruct I.invStructInv) hy
  obtain ⟨f, hf, hex, s, hs, hsE⟩ := hE.exists_isEquivalence_lift hA hX
  obtain ⟨f', hf', hex', s', hs', hsj⟩ := hj.exists_isEquivalence_lift hA hC
  obtain ⟨P, _, pa, pb, sqP, hP, -, -, -⟩ := exists_isPullback_terminalPart hA hX hC hf hf'
  let r := (terminalPart f).ι ≫ arrowsFrom.base f
  have hr := isIsofibration_terminalPart_base hex
  have : Quasicategory (fullSubcomplex (terminalPart f : SSet.{u}) (r.app _ ⁻¹' Q) : SSet.{u}) :=
    quasicategory_fullSubcomplex _
  have hφ := isEquivalence_lift_of_isPullback (r := r) hr hji
    (isIsofibration_terminalPart_base hex') hs' hsj
    ((isPullback_fullMap (F := r) (P := r.app _ ⁻¹' Q) (Q := Q) rfl).flip) sqP
  have hψ := hs.fullMap (P := E.app _ ⁻¹' Q) (Q := r.app _ ⁻¹' Q)
    (Set.ext fun x => by
      rw [← hsE]
      rfl)
    fun x y g hg hy => hQ' _ _ (g.map r) (hg.map r) hy
  refine ⟨(hψ.comp hφ).isPresentable_iff.2 hP, ?_⟩
  exact (isRightMap_fst_and_snd_of_isPullback (f := E) hji
    ((isPullback_fullMap (F := E) (P := E.app _ ⁻¹' Q) (Q := Q) rfl).flip) hX.1 hX.hasSmallLimits
    hC.1 hC.hasSmallLimits hE hj).1

end InfinityCat
