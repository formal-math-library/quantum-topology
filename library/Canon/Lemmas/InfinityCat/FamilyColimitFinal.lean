import Canon.InfinityCat.FamilyColimit
import Canon.InfinityCat.PrL
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FamilyCocone
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Straightening.Point
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The colimit of a family over a base with a final object

Let `p : R ⟶ S` be a family of presentable infinity-categories with colimit-preserving transport
and let the object `t` of `S` be final.  Transport along the arrows to `t` is a retraction of `R`
onto the fibre over `t`, and this retraction is a colimit of the family in `Pr^L`.

## Main results

* `InfinityCat.isFamilyColimit_of_homotopy`: a retraction onto a fibre along coCartesian edges is a
  colimit as soon as it is a cocone.
* `InfinityCat.isFamilyColimit_toPoint`: a single infinity-category is its own colimit.
* `InfinityCat.exists_isFamilyColimit_of_isStronglyFinal`: the colimit over a base with a final
  object.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {R S C E : SSet.{u}} {p : R ⟶ S}

/-- The component at `v` of the transformation induced by `h` stands for `h` followed by the map
of `v`. -/
theorem lift_const_whiskerRight_precompTransformation {X Y Z : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y)
    (g : Z ⟶ (ihom Y).obj E) (v : Z _⦋0⦌) :
    lift (SSet.const v) (𝟙 Δ[1]) ≫ (g ▷ Δ[1]) ≫ precompTransformation E h =
      MonoidalClosed.curry (h ≫ (homVertexEquiv Y E).symm (g.app _ v)) := by
  rw [precompTransformation, lift_whiskerRight_assoc, const_comp,
    ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  rw [show (homVertexEquiv Y E).symm (g.app _ v) =
      lift (𝟙 Y) (SSet.const (g.app _ v)) ≫ MonoidalClosed.uncurry (𝟙 _) from
    homVertexEquiv_symm_app_eq_lift_comp_uncurry (𝟙 _) (g.app _ v), MonoidalClosed.uncurry_id_eq_ev]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (ihom.ev _).app E) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [shuffle, comp_const]

/-- Let a map `c` of the total space to `C` have a section `i` in the fibre over `t`, and let the
composite of both be the end of a homotopy along coCartesian edges that starts at the identity.  If
`i` preserves colimits and `c` is a cocone, then `c` is a colimit of the family. -/
theorem isFamilyColimit_of_homotopy {t : S _⦋0⦌} (hp : IsCoCartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌, ∃ _ : (fibre p s : SSet.{u}).Quasicategory,
      IsPresentable.{w} (fibre p s : SSet.{u}))
    (htr : ∀ (s t : S _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{u}) ⟶ fibre p t),
      IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{w} T)
    (hC : ∃ _ : C.Quasicategory, IsPresentable.{w} C) {i : C ⟶ (fibre p t : SSet.{u})}
    (hi : SSet.PreservesSmallColimits.{w} i) {c : R ⟶ C} {h : R ⊗ Δ[1] ⟶ R} (h₀ : ι₀ ≫ h = 𝟙 R)
    (h₁ : ι₁ ≫ h = c ≫ i ≫ (fibre p t).ι)
    (hh : ∀ x : R _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)))
    (hc : i ≫ (fibre p t).ι ≫ c = 𝟙 C) (hcone : IsFamilyCocone.{w} p c) :
    IsFamilyColimit.{w} p c := by
  refine ⟨hp, hfib, htr, hC, hcone, fun E hE _ => ?_⟩
  have hc₁ : Subcomplex.range ((colimitPreservingMaps.{w} C E).ι ≫
      (MonoidalClosed.pre c).app E) ≤ familyCocones.{w} p E :=
    range_le_fullSubcomplex _ fun v => show IsFamilyCocone.{w} _ _ from
      (HigherCat.homVertexEquiv_symm_pre_app c E v.1).symm ▸
        hcone.comp ((vertex_mem_fullSubcomplex_iff _).1 v.2)
  have hc₂ : Subcomplex.range ((familyCocones.{w} p E).ι ≫
      (MonoidalClosed.pre (i ≫ (fibre p t).ι)).app E) ≤ colimitPreservingMaps.{w} C E :=
    range_le_fullSubcomplex _ fun v => show SSet.PreservesSmallColimits.{w} _ from
      (HigherCat.homVertexEquiv_symm_pre_app (i ≫ (fibre p t).ι) E v.1).symm ▸ by
        rw [Category.assoc]
        exact PresentableObj.preservesSmallColimits_comp hi
          (((vertex_mem_fullSubcomplex_iff _).1 v.2).1 t)
  have hpre : ∀ {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
      (MonoidalClosed.pre g).app E ≫ (MonoidalClosed.pre f).app E =
        (MonoidalClosed.pre (f ≫ g)).app E := fun f g => by rw [MonoidalClosed.pre_map]; rfl
  have hid : ∀ X : SSet.{u}, (MonoidalClosed.pre (𝟙 X)).app E = 𝟙 ((ihom X).obj E) := fun X => by
    rw [MonoidalClosed.pre_id]; rfl
  have : Quasicategory (familyCocones.{w} p E : SSet.{u}) := quasicategory_fullSubcomplex _
  have : Quasicategory (colimitPreservingMaps.{w} C E : SSet.{u}) := quasicategory_fullSubcomplex _
  refine ⟨Subcomplex.lift _ hc₁, Subcomplex.lift_ι _ _, inferInstance, inferInstance,
    Subcomplex.lift _ hc₂, ?_, ?_⟩
  · have e : Subcomplex.lift _ hc₁ ≫ Subcomplex.lift _ hc₂ = 𝟙 _ := by
      rw [← cancel_mono (colimitPreservingMaps.{w} C E).ι, Category.assoc,
        Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc, hpre, Category.assoc, hc, hid,
        Category.comp_id, Category.id_comp]
    rw [e]
    exact areNaturallyEquivalent_refl _
  · refine AreNaturallyEquivalent.symm (areNaturallyEquivalent_of_comp_ι
      ⟨((familyCocones.{w} p E).ι ▷ Δ[1]) ≫ precompTransformation E h, ?_, ?_, fun v => ?_⟩)
    · rw [ι₀_comp_assoc]
      erw [lift_const_precompTransformation]
      change (familyCocones.{w} p E).ι ≫ (MonoidalClosed.pre (ι₀ ≫ h)).app E = _
      rw [h₀, hid]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [ι₁_comp_assoc]
      erw [lift_const_precompTransformation]
      change (familyCocones.{w} p E).ι ≫ (MonoidalClosed.pre (ι₁ ≫ h)).app E = _
      rw [h₁]
      change _ = (Subcomplex.lift _ hc₂ ≫ Subcomplex.lift _ hc₁) ≫ (familyCocones.{w} p E).ι
      rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc, hpre]
    · rw [lift_const_whiskerRight_precompTransformation]
      have hG : IsFamilyCocone.{w} p ((homVertexEquiv _ E).symm v.1) :=
        (vertex_mem_fullSubcomplex_iff _).1 v.2
      obtain ⟨I⟩ := isInvertibleEdge_curry_of_components (h ≫ (homVertexEquiv _ E).symm v.1)
        fun k => by
          rw [← Category.assoc, SSet.yonedaEquiv_comp]
          obtain ⟨I⟩ := (hG.2 _ (hh k)).nonempty_invStruct
          exact ⟨I⟩
      exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **A family over the point**, that is a single presentable infinity-category, is its own
colimit. -/
theorem isFamilyColimit_toPoint [C.Quasicategory] (hC : IsPresentable.{w} C) :
    IsFamilyColimit.{w} (stdSimplex.isTerminalObj₀.from C) (𝟙 C) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  have hp := Straightening.isCoCartesianFibration_toPoint C
  have hS : ∀ {n : SimplexCategoryᵒᵖ} (x y : (Δ[0] : SSet.{u}).obj n), x = y :=
    fun x y => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  let i : ∀ s, C ⟶ (fibre (stdSimplex.isTerminalObj₀.from C) s : SSet.{u}) := fun s =>
    Subcomplex.lift (𝟙 C) (range_le_fibre _ s _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hi : ∀ s, i s ≫ (fibre (stdSimplex.isTerminalObj₀.from C) s).ι = 𝟙 C := fun s =>
    Subcomplex.lift_ι _ _
  have hi' : ∀ s, IsIso (i s) := fun s => ⟨(fibre _ s).ι, hi s, by
    rw [← cancel_mono (fibre (stdSimplex.isTerminalObj₀.from C) s).ι, Category.assoc, hi,
      Category.comp_id, Category.id_comp]⟩
  have hiso : ∀ {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f], SSet.PreservesSmallColimits.{w} f :=
    fun f _ _ _ _ _ hc => mapsToColimit_of_isIso f hc
  have hfib : ∀ s, ∃ _ : (fibre (stdSimplex.isTerminalObj₀.from C) s : SSet.{u}).Quasicategory,
      IsPresentable.{w} (fibre (stdSimplex.isTerminalObj₀.from C) s : SSet.{u}) := fun s => by
    have := quasicategory_of_iso (asIso (i s))
    exact ⟨this, (IsEquivalence.isPresentable_iff (isEquivalence_of_isIso (i s))).1 hC⟩
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  refine isFamilyColimit_of_homotopy hp hfib (fun s s' f T hT => ?_) ⟨inferInstance, hC⟩
    (hiso (i t)) (h := fst C Δ[1]) (ι₀_fst C) (by rw [ι₁_fst, hi, Category.comp_id]) (fun x => ?_)
    (by rw [← Category.assoc, hi, Category.comp_id]) ⟨fun s => ?_, fun e he => ?_⟩
  · obtain rfl := hS s s'
    obtain ⟨hq, hs⟩ := hfib s
    exact preservesSmallColimits_of_areNaturallyEquivalent (fun K hK => hs.hasColimitsOfShape hK)
      (hiso (𝟙 _)) ((isAssociatedFunctor_id hp s).areNaturallyEquivalent hp (hS _ _) hT)
  · rw [lift_fst]
    exact (show SSet.yonedaEquiv (SSet.const x : Δ[1] ⟶ C) = C.σ 0 x from congrArg
      (fun r => C.map r _) (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))) ▸
        isCoCartesianEdge_σ hp.1 x
  · have : IsIso (fibre (stdSimplex.isTerminalObj₀.from C) s).ι :=
      IsIso.of_isIso_fac_left (hi s)
    rw [Category.comp_id]
    exact hiso _
  · have := hp.1
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_of_degenerate (s := t) he (hS _ _)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **The colimit over a base with a final object** is the fibre over it: the members of the family
are carried there by transport along the arrows to the final object. -/
theorem exists_isFamilyColimit_of_isStronglyFinal [Quasicategory S] {t : S _⦋0⦌}
    (ht : IsStronglyFinal t) (hp : IsCoCartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌, ∃ _ : (fibre p s : SSet.{u}).Quasicategory,
      IsPresentable.{w} (fibre p s : SSet.{u}))
    (htr : ∀ (s t : S _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{u}) ⟶ fibre p t),
      IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{w} T) :
    ∃ c : R ⟶ (fibre p t : SSet.{u}), (fibre p t).ι ≫ c = 𝟙 _ ∧ IsFamilyColimit.{w} p c := by
  have : InnerFibration p := hp.1
  obtain ⟨K, K₀, K₁, hK⟩ := ht.exists_contraction
  have hconst : ∀ Z : SSet.{u}, (SSet.const t : Z ⟶ S) ▷ Δ[1] ≫ K = SSet.const t := fun Z => by
    rw [show (SSet.const t : Z ⟶ S) =
        stdSimplex.isTerminalObj₀.from Z ≫ SSet.yonedaEquiv.symm t by
      rw [SSet.yonedaEquiv_symm_zero, comp_const], comp_whiskerRight_assoc, hK, comp_const]
  obtain ⟨G, hGp, hGi, hG₀, hG⟩ := hp.exists_coCartesian_homotopy_of_mono (fibre p t).ι (𝟙 R)
    (p ▷ Δ[1] ≫ K) (fst _ _ ≫ (fibre p t).ι)
    (by rw [ι₀_comp_assoc, K₀, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, fibre_ι_comp, comp_const, ← comp_whiskerRight_assoc, fibre_ι_comp,
      hconst])
    (by rw [ι₀_fst_assoc, Category.comp_id]) fun k => by
      rw [lift_fst_assoc, const_comp]
      exact (show SSet.yonedaEquiv (SSet.const ((fibre p t).ι.app _ k) : Δ[1] ⟶ R) = R.σ 0 _ from
        congrArg (fun r => R.map r _) (Quiver.Hom.unop_inj
          (SimplexCategory.isTerminalZero.hom_ext _ _))) ▸ isCoCartesianEdge_σ hp.1 _
  have hmem : (ι₁ ≫ G) ≫ p = SSet.const t := by
    rw [Category.assoc, hGp, ι₁_comp_assoc, K₁, comp_const]
  let c : R ⟶ (fibre p t : SSet.{u}) := Subcomplex.lift (ι₁ ≫ G) (range_le_fibre p t _ hmem)
  have hc : c ≫ (fibre p t).ι = ι₁ ≫ G := Subcomplex.lift_ι _ _
  have hιc : (fibre p t).ι ≫ c = 𝟙 _ := by
    rw [← cancel_mono (fibre p t).ι, Category.assoc, hc, ← ι₁_comp_assoc, hGi, ι₁_fst_assoc,
      Category.id_comp]
  refine ⟨c, hιc, isFamilyColimit_of_homotopy hp hfib htr (hfib t) (i := 𝟙 _)
    (fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc) hG₀ (by rw [Category.id_comp, hc]) hG
    (by rw [Category.id_comp, hιc]) ⟨fun s => ?_, fun e he => ?_⟩⟩
  · let f : Edge s t := Edge.mk (SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ K))
      ((δ_one_component K s).trans (congrArg (fun φ => φ.app _ s) K₀))
      ((δ_zero_component K s).trans
        ((congrArg (fun φ => φ.app _ s) K₁).trans (SSet.const_app_vertex t s)))
    refine htr s t f _ ⟨(fibre p s).ι ▷ Δ[1] ≫ G, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
    · rw [Category.assoc, hGp, ← comp_whiskerRight_assoc, fibre_ι_comp,
        show SSet.yonedaEquiv.symm f.edge = lift (SSet.const s) (𝟙 Δ[1]) ≫ K from
          Equiv.symm_apply_apply _ _, ← Category.assoc]
      refine congrArg (· ≫ K) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp [comp_const]
      · simp
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hG _
    · rw [ι₀_comp_assoc, hG₀, Category.comp_id]
    · rw [ι₁_comp_assoc, Category.assoc, hc]
  · obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (Edge.mk' (c.app _ e)) (by
      have h : (c.app _ e).1 = (ι₁ ≫ G).app _ e := congrArg (fun φ => φ.app _ e) hc
      change IsCoCartesianEdge p (c.app _ e).1
      rw [h]
      exact isCoCartesianEdge_app_end hp.1 G e (by rw [hG₀]; exact he) hG)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat
