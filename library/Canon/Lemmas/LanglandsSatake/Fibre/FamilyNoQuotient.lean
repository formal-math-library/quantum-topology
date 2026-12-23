/-
A family that is locally a product with the base has no quotient on a fibre.
-/
import Canon.Lemmas.LanglandsSatake.Exact.CostalkBound
import Canon.Lemmas.LanglandsSatake.Exact.CostalkPoints
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyDual
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyFibreChart
import Canon.Lemmas.LanglandsSatake.InvariantAlong.SatakeAbelian
import Canon.Lemmas.LanglandsSatake.Level.Spreading

/-!
# A family that is locally a product has no quotient on a fibre

A module which near every rational point of a fibre is zero or the direct image along a closed
immersion of the inverse image, along the projection which forgets a base of positive dimension,
of a module, has no non-zero quasi-coherent submodule or quotient on the fibre. A module without
such quotients has no non-zero map to a quasi-coherent module vanishing off the fibre.

## Main results

* `LanglandsSatake.eq_zero_of_no_quotient`
* `LanglandsSatake.eq_zero_pushforward_homology`: no map to the cohomology of a fibre.
* `LanglandsSatake.minimal_of_local_product`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- **No map to the fibre.** A quasi-coherent module without non-zero quasi-coherent quotient
vanishing on an open has no non-zero map to such a module. -/
theorem eq_zero_of_no_quotient {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom]
    {U : T.left.Opens} {M M' : SheafOfModules.{u} (differentialOperatorSheaf T)}
    (hM : isQuasicoherentDModule T M)
    (h : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T)) (p : M ⟶ Q), Epi p →
      isQuasicoherentDModule T Q → IsZero (Q.over U) → IsZero Q)
    (hM' : isQuasicoherentDModule T M') (h' : IsZeroOn M' U) (g : M ⟶ M') : g = 0 := by
  have hQ : isQuasicoherentDModule T (Abelian.coimage g) :=
    isQuasicoherentDModule_cokernel _ (isQuasicoherentDModule_kernel g hM hM') hM
  have hz : IsZero (Abelian.coimage g) := h _ (Abelian.coimage.π g) inferInstance hQ
    ((SheafOfModules.isZero_over_iff _).2 (isZeroOn_of_mono (Abelian.factorThruCoimage g) h'))
  rw [← Abelian.coimage.fac g, hz.eq_of_src (Abelian.factorThruCoimage g) 0, comp_zero]

variable [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

/-- **No map to the cohomology of a fibre.** A quasi-coherent module without quotient on a fibre
has no non-zero map to the direct image along the fibre of a cohomology of a holonomic complex
there. -/
theorem eq_zero_pushforward_homology {T T₀ : SmoothVariety k} [Smooth T.obj.hom]
    [Smooth T₀.obj.hom] (ι : T₀ ⟶ T) [IsClosedImmersion (toSchemeHom ι)] {U : T.obj.left.Opens}
    (hU : toSchemeHom ι ⁻¹ᵁ U = ⊥)
    {M : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (hM : isQuasicoherentDModule T.obj M)
    (h : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (p : M ⟶ Q), Epi p →
      isQuasicoherentDModule T.obj Q → IsZero (Q.over U) → IsZero Q)
    (K : Hol.{w} T₀) (n : ℤ)
    (g : M ⟶ (pushforwardDModule ι.hom).obj ((homologyFunctor _ n).obj K.obj)) : g = 0 :=
  have : IsClosedImmersion ι.hom.left := ‹IsClosedImmersion (toSchemeHom ι)›
  eq_zero_of_no_quotient hM h (isHolonomicDModule_pushforward ι (K.property.2 n)).1.1
    ((isZeroOn_pushforwardDModule_iff ι.hom _).2 fun _ hV => subsingleton_of_forall_eq 0 fun _ =>
      dSections_ext_nhds fun _ hz => (hU.le (hV hz)).elim) g

omit [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Opens holding every rational point cover. -/
theorem exists_mem_of_forall_point {Z : SmoothVariety k} {κ : Type*} (W : κ → Z.obj.left.Opens)
    (h : ∀ x : point ⟶ Z, ∃ a, pointImage x ∈ W a) (p : Z.obj.left) : ∃ a, p ∈ W a := by
  by_contra hp
  have := Z.property.1
  have : JacobsonSpace Z.obj.left := LocallyOfFiniteType.jacobsonSpace Z.obj.hom
  have hC : IsClosed (⋃ a, (W a : Set Z.obj.left))ᶜ :=
    (isOpen_iUnion fun a => (W a).isOpen).isClosed_compl
  obtain ⟨q, hq, hqc⟩ := nonempty_inter_closedPoints
    (show (⋃ a, (W a : Set Z.obj.left))ᶜ.Nonempty from
      ⟨p, fun hp' => hp (by simpa using hp')⟩) hC.isLocallyClosed
  obtain ⟨x, rfl⟩ := exists_pointImage_eq q (mem_closedPoints_iff.1 hqc)
  obtain ⟨a, ha⟩ := h x
  exact hq (Set.mem_iUnion.2 ⟨a, ha⟩)

include I in
/-- **No submodule and no quotient on a fibre of a local product.** -/
theorem minimal_of_local_product {T S Z : SmoothVariety k} (base : T ⟶ S) (i : Z ⟶ T)
    [IsClosedImmersion (toSchemeHom i)] (z : Z ⟶ point) (s : point ⟶ S)
    (hfib : IsPullback (toSchemeHom i) (toSchemeHom z) (toSchemeHom base) (toSchemeHom s))
    (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom (toPoint S))] (hd : 1 ≤ d)
    {U : T.obj.left.Opens} (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom i))
    {M : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hM : IsHolonomicDModule M)
    (K : Hol.{w} T) (e : K.obj ≅ (singleFunctor _ 0).obj M)
    (hloc : ∀ x : point ⟶ Z, ∃ W : T.obj.left.Opens, pointImage (x ≫ i) ∈ W ∧
      (IsZero ((P.holPull (openInclusion T W)).obj K) ∨
        ∃ (T₁ V : SmoothVariety k) (ι : T₁ ⟶ restrictOpen T W) (f : T₁ ⟶ V) (K₁ : Hol.{w} V),
          IsClosedImmersion (toSchemeHom ι) ∧
          IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T W ≫ base))
            (toSchemeHom (toPoint V)) (toSchemeHom (toPoint S)) ∧
          (K₁.obj.IsLE d ∧ K₁.obj.IsGE d) ∧
          Nonempty ((P.holPull (openInclusion T W)).obj K ≅
            (P.holPush ι).obj ((P.holPull f).obj K₁)))) :
    (∀ (N : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (f : N ⟶ M), Mono f →
      isQuasicoherentDModule T.obj N → IsZero (N.over U) → IsZero N) ∧
    ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (p : M ⟶ Q), Epi p →
      isQuasicoherentDModule T.obj Q → IsZero (Q.over U) → IsZero Q := by
  obtain ⟨W, hW⟩ := Classical.axiom_of_choice hloc
  have key : ∀ x, ((P.holPull (openInclusion Z (toSchemeHom i ⁻¹ᵁ W x))).obj
      ((P.holPull i).obj K)).obj.IsGE 1 ∧
      ((P.holPull (openInclusion Z (toSchemeHom i ⁻¹ᵁ W x))).obj
        ((P.holPull i).obj ((P.holDual T).obj (Opposite.op K)))).obj.IsGE 1 := fun x => by
    rcases (hW x).2 with h | ⟨T₁, V, ι, f, K₁, hι, hbase, ⟨hle, hge⟩, ⟨a⟩⟩
    · let r := restrictHom i (W x) (toSchemeHom i ⁻¹ᵁ W x) le_rfl
      obtain ⟨c₁⟩ := P.nonempty_holPullComp (openInclusion Z (toSchemeHom i ⁻¹ᵁ W x)) i
      obtain ⟨c₂⟩ := P.nonempty_holPullComp r (openInclusion T (W x))
      obtain ⟨δ⟩ := nonempty_holDual_holPull_openInclusion_iso I T (W x) K
      let c (A : Hol.{w} T) : (P.holPull (openInclusion Z (toSchemeHom i ⁻¹ᵁ W x))).obj
          ((P.holPull i).obj A) ≅ (P.holPull r).obj ((P.holPull (openInclusion T (W x))).obj A) :=
        c₁.app A ≪≫
          (eqToIso (congrArg P.holPull (restrictHom_comp i (W x) _ le_rfl).symm)).app A ≪≫
            (c₂.app A).symm
      exact ⟨isGE_obj_of_isZero (((P.holPull r).map_isZero h).of_iso (c K)) 1,
        isGE_obj_of_isZero (((P.holPull r).map_isZero
          (((P.holDual _).map_isZero h.op).of_iso δ.symm)).of_iso (c _)) 1⟩
    · have : SmoothOfRelativeDimension d f.hom.left :=
        (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback hbase.flip ‹_›
      obtain ⟨g, ι₀, hgf, hι₀, hsq⟩ := exists_fibre_chart (W x) ι f base hbase i z s hfib
      have : SmoothOfRelativeDimension 0 (g ≫ f).hom.left := by
        have : IsOpenImmersion (g ≫ f).hom.left := by
          rw [hgf]
          exact inferInstanceAs (IsOpenImmersion (𝟙 V.obj.left))
        infer_instance
      exact ⟨isGE_pull_of_localForm (P := P) I (W x) ι f i g ι₀ hsq 0 K₁ d (hK := hge) a 1
          (by omega),
        isGE_pull_holDual_of_localForm (P := P) I (W x) ι f i g ι₀ hsq d 0 K₁ d a 1 (by omega)⟩
  exact minimal_of_fibre_bounds I i hU hM K e (fun x => toSchemeHom i ⁻¹ᵁ W x)
    (exists_mem_of_forall_point _ fun x => ⟨x, (hW x).1⟩) (fun x => (key x).1) fun x => (key x).2

end LanglandsSatake

end
