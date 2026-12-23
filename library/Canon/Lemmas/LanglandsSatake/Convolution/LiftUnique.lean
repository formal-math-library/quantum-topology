import Canon.Lemmas.LanglandsSatake.Convolution.TorsorProduct
import Canon.Lemmas.LanglandsSatake.Convolution.ProductCharts
import Canon.Lemmas.LanglandsSatake.Fibre.FibreBaseChange

/-!
# A module is determined by its lift

Let `q : Z ⟶ B` be a torsor under a smooth connected group over a closed set `E` of `Z`, locally a
product, let `s : Z × Y ⟶ Z × V` be a closed immersion over `Z` and `π = s ≫ (q × V)`. A holonomic
module on `B × V` that is supported on the closure of the image of `E × Y` is determined by its lift
along `π`, the lowest cohomology with support on `E × Y` of its inverse image.

## Main results

* `LanglandsSatake.mem_of_mem_closure_image_of_productCharts`: a closed set that is saturated over
  `E` is the preimage of the closure of its image.
* `LanglandsSatake.nonempty_sectionsLift_iso_pushforward`: the lift through a closed subvariety.
* `LanglandsSatake.nonempty_iso_of_sectionsLift_shear_iso`: a module is determined by its lift
  along `π`.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

section Saturated

variable {k : Type u} [Field k] {Z B : SmoothVariety k} {q : Z ⟶ B}
  {E : Closeds Z.obj.left.toTopCat} {W : B.obj.left.Opens} {K : Type u} [CommRing K] [Algebra k K]

/-- **A saturated closed set is the preimage of its image**, for a map with product charts. -/
theorem mem_of_mem_closure_image_of_productCharts (ε : K →ₐ[k] k)
    (h : ∀ b ∉ W, ∃ U, b ∈ U ∧ HasProductChart q E W K U) (hEW : ∀ p ∈ E, toSchemeHom q p ∉ W)
    {R : Set Z.obj.left} (hR : IsClosed R)
    (hsat : ∀ z ∈ E, ∀ z' ∈ E, toSchemeHom q z = toSchemeHom q z' → z' ∈ R → z ∈ R)
    {z : Z.obj.left} (hz : z ∈ E)
    (hcl : toSchemeHom q z ∈ closure (toSchemeHom q '' {p | p ∈ E ∧ p ∈ R})) : z ∈ R := by
  obtain ⟨U, hzU, _, Y, i, p, r, rfl, -, hpq, hpb, -, hover⟩ := h _ (hEW z hz)
  -- a section of the chart
  have hε : Spec.map (CommRingCat.ofHom ε.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k K)) = 𝟙 _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show ε.toRingHom.comp (algebraMap k K) =
      RingHom.id k from RingHom.ext ε.commutes]
    exact Spec.map_id _
  let f := i ≫ openInclusion Z (toSchemeHom q ⁻¹ᵁ U)
  let σ := hpb.lift (𝟙 _) ((restrictOpen B U).obj.hom ≫ Spec.map (CommRingCat.ofHom ε.toRingHom))
    (by rw [Category.assoc, hε, Category.comp_id, Category.id_comp])
  have hσ : (σ ≫ toSchemeHom f) ≫ toSchemeHom q = toSchemeHom (openInclusion B U) := by
    have h₁ : toSchemeHom f ≫ toSchemeHom q = toSchemeHom p ≫ toSchemeHom (openInclusion B U) :=
      (congrArg toSchemeHom hpq).symm
    rw [Category.assoc, h₁, ← Category.assoc, hpb.lift_fst, Category.id_comp]
  let g : U.toScheme ⟶ Z.obj.left := σ ≫ toSchemeHom f
  have hg (u : U.toScheme) : toSchemeHom q (g u) = u.1 := congrArg (fun φ => φ u) hσ
  have hgE (u : U.toScheme) (hu : u.1 ∉ W) : g u ∈ E :=
    (hover (σ u)).resolve_left fun h' => hu (hg u ▸ h')
  refine hsat z hz (g ⟨_, hzU⟩) (hgE ⟨_, hzU⟩ (hEW z hz)) (hg ⟨_, hzU⟩).symm ?_
  by_contra hno
  obtain ⟨O, hO, hOg⟩ := isOpen_induced_iff.1 (hR.isOpen_compl.preimage g.continuous)
  obtain ⟨_, ⟨hbO, hbU⟩, z', ⟨hz'E, hz'R⟩, rfl⟩ := mem_closure_iff.1 hcl (O ∩ U) (hO.inter U.2)
    ⟨hOg.ge hno, hzU⟩
  have hno' : g ⟨_, hbU⟩ ∉ R := (Set.ext_iff.1 hOg ⟨_, hbU⟩).1 hbO
  exact hno' (hsat _ (hgE ⟨_, hbU⟩ (hEW z' hz'E)) z' hz'E (hg ⟨_, hbU⟩) hz'R)

end Saturated

section Lift

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {Z B Y : SmoothVariety k} {q : Z ⟶ B}
  (s : Y ⟶ Z) [IsClosedImmersion (toSchemeHom s)] {E : Closeds Z.obj.left.toTopCat}
  {E' : Closeds Y.obj.left.toTopCat} (hE : ∀ p, p ∈ E' ↔ toSchemeHom s p ∈ E) (d : ℕ)

include I hE in
/-- **The lift through a closed subvariety.** If `C` vanishes on an open `O` and `E` is in the image
of `s` off the preimage of `O`, the lift of `C` along `q` is the direct image of its lift along
`s ≫ q`. -/
theorem nonempty_sectionsLift_iso_pushforward
    {C : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    (hC : haveI := B.property.1; IsHolonomicDModule C) {O : B.obj.left.Opens} (hO : IsZeroOn C O)
    (hcover : ∀ z ∈ E, toSchemeHom q z ∉ O → z ∈ Set.range (toSchemeHom s)) :
    haveI := Y.property.1
    haveI := Z.property.1
    Nonempty ((sectionsLift E d q).obj C ≅
      (pushforwardDModule s.hom).obj ((sectionsLift E' d (s ≫ q)).obj C)) := by
  have := B.property.1
  have := Z.property.1
  have := Y.property.1
  have : IsClosedImmersion s.hom.left := ‹IsClosedImmersion (toSchemeHom s)›
  let C₀ : Hol.{w} B := ⟨_, holonomicComplexes_single B.obj hC⟩
  let U : Z.obj.left.Opens := E.compl
  let M := (supportFunctor I.operations U).obj ((P.holPull q).obj C₀)
  obtain ⟨eS⟩ := nonempty_supportFunctor_iso I E U rfl
  let eM : M.obj ≅ (derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
      ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj C)) := eS.app _
  have hM : I.operations.vanishesOn Z (U ⊔ toSchemeHom q ⁻¹ᵁ O) M := vanishesOn_sup I.operations
    (isSupportPart_supportι I.operations U _).vanishesOn (vanishesOn_supportFunctor_obj I.operations
      (I.operations.vanishesOn_pull q ((vanishesOn_single_iff I O C₀ hC.1.1 (Iso.refl _)).2 hO)))
  obtain ⟨c⟩ := nonempty_push_pull_iso_of_vanishesOn P I s (U ⊔ toSchemeHom q ⁻¹ᵁ O) (fun p => by
    by_cases hp : p ∈ U ⊔ toSchemeHom q ⁻¹ᵁ O
    · exact Or.inl hp
    · exact Or.inr (hcover p (not_not.1 fun h => hp (Or.inl h)) fun h => hp (Or.inr h))) hM
  obtain ⟨e⟩ := nonempty_shriekPullback_supportedSections_iso P I s E E' hE
    ((P.holPull q).obj C₀).property
  obtain ⟨t⟩ := I.operations.pullComp s q
  let N := (derivedSupportedSections E' (differentialOperatorSheaf Y.obj)).obj
    ((shriekPullback (s ≫ q).hom).obj ((singleFunctor _ 0).obj C))
  let eN : ((P.holPull s).obj M).obj ≅ N := (shriekPullback s.hom).mapIso eM ≪≫ e ≪≫
    (derivedSupportedSections E' _).mapIso ((holonomicComplexes Y.obj).ι.mapIso (t.app C₀))
  obtain ⟨b, hb⟩ : ∃ b, N.IsLE b := ((P.holPull s).obj M).property.1.2.imp fun b hb =>
    @Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ eN b hb
  obtain ⟨r⟩ := nonempty_homology_directImage_closedImmersion_iso s.hom N b (-(d : ℤ))
  exact ⟨(homologyFunctor _ _).mapIso (eM.symm ≪≫ (holonomicComplexes Z.obj).ι.mapIso c.symm ≪≫
    (directImage s.hom).mapIso eN) ≪≫ r⟩

variable {W : B.obj.left.Opens} {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K]
  [IsDomain K] (ε : K →ₐ[k] k) {d}
  (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include I hE ε hd in
/-- **A module is determined by its lift through a closed subvariety.** -/
theorem nonempty_iso_of_sectionsLift_comp_iso
    (h : ∀ b ∉ W, ∃ U, b ∈ U ∧ HasProductChart q E W K U) (hEW : ∀ p ∈ E, toSchemeHom q p ∉ W)
    {C C' : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    (hC : haveI := B.property.1; IsHolonomicDModule C)
    (hC' : haveI := B.property.1; IsHolonomicDModule C') {O : B.obj.left.Opens} (hWO : W ≤ O)
    (hO : IsZeroOn C O) (hO' : IsZeroOn C' O)
    (hcover : ∀ z ∈ E, toSchemeHom q z ∉ O → z ∈ Set.range (toSchemeHom s))
    (e : Nonempty ((sectionsLift E' d (s ≫ q)).obj C ≅ (sectionsLift E' d (s ≫ q)).obj C')) :
    Nonempty (C ≅ C') := by
  have := Y.property.1
  have := Z.property.1
  obtain ⟨a⟩ := nonempty_sectionsLift_iso_pushforward I s hE d hC hO hcover
  obtain ⟨a'⟩ := nonempty_sectionsLift_iso_pushforward I s hE d hC' hO' hcover
  obtain ⟨e⟩ := e
  let i := a ≪≫ (pushforwardDModule s.hom).mapIso e ≪≫ a'.symm
  have hz {M : SheafOfModules.{u} (differentialOperatorSheaf B.obj)} (hM : IsZeroOn M O) :
      IsZeroOn M W := fun V hV => hM V (hV.trans hWO)
  have hbij := fun {A A'} =>
    bijective_sectionsLift_map_of_productCharts I ε hd h hEW (A := A) (A' := A')
  obtain ⟨f, hf⟩ := (hbij ⟨hC, hz hO⟩ ⟨hC', hz hO'⟩).2 i.hom
  obtain ⟨g, hg⟩ := (hbij ⟨hC', hz hO'⟩ ⟨hC, hz hO⟩).2 i.inv
  refine ⟨f, g, (hbij ⟨hC, hz hO⟩ ⟨hC, hz hO⟩).1 ?_, (hbij ⟨hC', hz hO'⟩ ⟨hC', hz hO'⟩).1 ?_⟩
  · exact (Functor.map_comp _ f g).trans ((congrArg₂ (· ≫ ·) hf hg).trans
      (i.hom_inv_id.trans (CategoryTheory.Functor.map_id _ _).symm))
  · exact (Functor.map_comp _ g f).trans ((congrArg₂ (· ≫ ·) hg hf).trans
      (i.inv_hom_id.trans (CategoryTheory.Functor.map_id _ _).symm))

end Lift

section Torsor

attribute [local instance] smooth_smoothVariety smooth_prodObj quasiCompact_prodObj
  smooth_prodObj₂ quasiCompact_prodObj₂

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X Z Y V : SmoothVariety k}
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  {d : ℕ} (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {B T : SmoothVariety k} {q : Z ⟶ B} {p₂ p₁ : T ⟶ Z} {γ : X ⟶ T} {f a : X ⟶ Z}
  (E : Closeds Z.obj.left.toTopCat) (W : B.obj.left.Opens)

include I ε hd in
/-- **A module is determined by its lift to a torsor.** -/
theorem nonempty_iso_of_sectionsLift_shear_iso
    (h : IsPullback (toSchemeHom p₂) (toSchemeHom p₁) (toSchemeHom q) (toSchemeHom q))
    (hf : γ ≫ p₁ = f) (ha : γ ≫ p₂ = a)
    (hcover : ∀ p, toSchemeHom p₁ p ∈ E → toSchemeHom p₂ p ∈ E → p ∈ Set.range (toSchemeHom γ))
    (hchart : ∀ b ∉ W, ∃ U, b ∈ U ∧ HasProductChart q E W K U) (hEW : ∀ p ∈ E, toSchemeHom q p ∉ W)
    {s : prodVariety Z Y ⟶ prodVariety Z V} [IsClosedImmersion (toSchemeHom s)]
    (hs : s ≫ prodVarietyFst Z V = prodVarietyFst Z Y)
    {π : prodVariety Z Y ⟶ prodVariety B V} (hπ : s ≫ prodVarietyMap q V = π)
    {θ : prodVariety X Y ⟶ prodVariety X Y} (hθ : θ ≫ prodVarietyFst X Y = prodVarietyFst X Y)
    (hθs : prodVarietyMap a Y ≫ s ≫ prodVarietySnd Z V =
      θ ≫ prodVarietyMap f Y ≫ s ≫ prodVarietySnd Z V)
    {C C' : SheafOfModules.{u} (differentialOperatorSheaf (prodVariety B V).obj)}
    (hC : IsHolonomicDModule C) (hC' : IsHolonomicDModule C') {O : (prodVariety B V).obj.left.Opens}
    (hO : (O : Set (prodVariety B V).obj.left) =
      (closure (toSchemeHom π '' {p | toSchemeHom (prodVarietyFst Z Y) p ∈ E}))ᶜ)
    (hC₀ : IsZeroOn C O) (hC₀' : IsZeroOn C' O)
    (e : Nonempty ((sectionsLift (E.preimage (toSchemeHom (prodVarietyFst Z Y)).continuous) d π).obj
      C ≅ (sectionsLift (E.preimage (toSchemeHom (prodVarietyFst Z Y)).continuous) d π).obj C')) :
    Nonempty (C ≅ C') := by
  subst hπ
  have hsE (p) : toSchemeHom (prodVarietyFst Z V) (toSchemeHom s p) =
      toSchemeHom (prodVarietyFst Z Y) p := congrArg (fun g => toSchemeHom g p) hs
  have hE' (p) (hp : toSchemeHom (prodVarietyFst Z Y) p ∈ E) :
      toSchemeHom (prodVarietyFst Z V) (toSchemeHom s p) ∈ E := (hsE p).symm ▸ hp
  have hchart' : ∀ b ∉ toSchemeHom (prodVarietyFst B V) ⁻¹ᵁ W, ∃ U, b ∈ U ∧ HasProductChart
      (prodVarietyMap q V) (E.preimage (toSchemeHom (prodVarietyFst Z V)).continuous)
        (toSchemeHom (prodVarietyFst B V) ⁻¹ᵁ W) K U := fun b hb => by
    obtain ⟨U, hbU, hU⟩ := hchart _ hb
    exact ⟨_, hbU, hU.prod V⟩
  have hEW' : ∀ p ∈ E.preimage (toSchemeHom (prodVarietyFst Z V)).continuous,
      toSchemeHom (prodVarietyMap q V) p ∉ toSchemeHom (prodVarietyFst B V) ⁻¹ᵁ W := fun p hp h =>
    hEW _ hp (prodVarietyFst_prodVarietyMap_apply q V p ▸ h)
  have hmem (b) : b ∉ O ↔ b ∈ closure (toSchemeHom (s ≫ prodVarietyMap q V) ''
      {p | toSchemeHom (prodVarietyFst Z Y) p ∈ E}) := by
    rw [← SetLike.mem_coe, hO, Set.notMem_compl_iff]
  refine nonempty_iso_of_sectionsLift_comp_iso I s (fun p => ?_) ε hd hchart' hEW' hC hC'
    (fun b hb => not_not.1 fun hbO => ?_) hC₀ hC₀' (fun z hz hzO => ?_) e
  · change toSchemeHom (prodVarietyFst Z Y) p ∈ E ↔
      toSchemeHom (prodVarietyFst Z V) (toSchemeHom s p) ∈ E
    rw [hsE]
  · refine closure_minimal (t := (toSchemeHom (prodVarietyFst B V) ⁻¹ᵁ W : Set _)ᶜ) ?_
      (toSchemeHom (prodVarietyFst B V) ⁻¹ᵁ W).2.isClosed_compl ((hmem b).1 hbO) hb
    rintro _ ⟨p, hp, rfl⟩
    exact hEW' (toSchemeHom s p) (hE' p hp)
  · refine mem_of_mem_closure_image_of_productCharts ε hchart' hEW'
      (toSchemeHom s).isClosedEmbedding.isClosed_range
      (fun z hz z' hz' => mem_range_of_shear h hf ha hcover hs hθ hθs hz hz') hz
      (closure_mono ?_ ((hmem _).1 hzO))
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨toSchemeHom s p, ⟨hE' p hp, p, rfl⟩, rfl⟩

end Torsor

end LanglandsSatake
end
