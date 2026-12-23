import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionRestrictionLifts

/-!
# Sections that extend a given one

Let `π : E ⟶ S` be an inner fibration and `i : A ⟶ M` a monomorphism over `S`.  The maps from `M` to
`E` over `S` with a given property that restrict to a given map on `A` are a fibre of restriction
along `i`, which is an isofibration.  So an equivalence of restriction functors for `M` and for `A`
gives one for these maps.

## Main definitions and results

* `InfinityCat.sectionsExtending`: the maps that extend a given one.
* `InfinityCat.isIsofibration_sectionsPrecomposition`: restriction along a monomorphism.
* `InfinityCat.isEquivalence_sectionsExtending`: equivalences of maps that extend a given one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {A B M P E S : SSet.{u}} {π : E ⟶ S} {m : M ⟶ S} {i : A ⟶ M} {a : A ⟶ S}

/-- Restriction of sections with a property along a monomorphism is an isofibration, if the
property upstairs is invariant under natural equivalence over the base. -/
theorem isIsofibration_sectionsPrecomposition [InnerFibration π] [Quasicategory S]
    [Mono i] (hi : i ≫ m = a) {QM : (M ⟶ E) → Prop} {QA : (A ⟶ E) → Prop}
    (h : ∀ G : M ⟶ E, G ≫ π = m → QM G → QA (i ≫ G))
    (hM : ∀ F G : M ⟶ E, AreNaturallyEquivalentOver π F G → QM F → QM G) :
    IsIsofibration (sectionsPrecomposition (π := π) (P := QA) (Q := QM) hi h) := by
  have hAB : ∀ s ∈ {x | QM ((homVertexEquiv M E).symm x)}, (sections π m).obj (op ⦋0⦌) s →
      ((MonoidalClosed.pre i).app E).app _ s ∈ {x | QA ((homVertexEquiv A E).symm x)} :=
    fun s hs hs' => by
      rw [Set.mem_ofPred_eq, HigherCat.homVertexEquiv_symm_pre_app]
      exact h _ (sectionsWith_vertex (P := QM) ⟨s, hs', (vertex_mem_fullSubcomplex_iff _).2 hs⟩).1
        hs
  refine ⟨inferInstance, inferInstance,
    FieldTheoryResults.DefectTriple.innerFibration_restrict (q := π) i hi hAB, fun x y f hf => ?_⟩
  obtain ⟨x', e, he, h'⟩ := FieldTheoryResults.DefectTriple.exists_invertible_lift (q := π) i hi hAB
    (fun x y hxy => hM _ _ hxy) x f (CoreKan.isInvertibleEdge_of_invStruct hf.some)
  exact ⟨x', e, he.nonempty_invStruct, h'⟩

variable (π m i) in
/-- The sections of `π` over `m` with the property `Q` that restrict to `ψ` along `i`. -/
abbrev sectionsExtending (Q : (M ⟶ E) → Prop) (ψ : A ⟶ E) : ((ihom M).obj E).Subcomplex :=
  sectionsWith π m Q ⊓ fibre ((MonoidalClosed.pre i).app E) (homVertexEquiv A E ψ)

/-- A map over the base with a property, as a vertex. -/
def sectionsWithVertex {Q : (M ⟶ E) → Prop} (F : M ⟶ E) (hF : F ≫ π = m) (h : Q F) :
    (sectionsWith π m Q : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv M E F, (vertex_mem_fibre_iff _ _ _).2 ((homVertexEquiv M S).symm.injective (by
    rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hF])),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      exact h)⟩

variable {QM : (M ⟶ E) → Prop} {QA : (A ⟶ E) → Prop}

/-- The sections that restrict to `ψ` are the fibre of restriction. -/
theorem exists_sectionsExtending_iso (hi : i ≫ m = a)
    (h : ∀ G : M ⟶ E, G ≫ π = m → QM G → QA (i ≫ G)) {ψ : A ⟶ E} (hψ : ψ ≫ π = a) (hQ : QA ψ) :
    ∃ e : (sectionsExtending π m i QM ψ : SSet.{u}) ≅
        (fibre (sectionsPrecomposition (π := π) hi h) (sectionsWithVertex ψ hψ hQ) : SSet.{u}),
      e.hom ≫ (fibre _ _).ι ≫ (sectionsWith π m QM).ι = (sectionsExtending π m i QM ψ).ι := by
  let ρ := sectionsPrecomposition (π := π) (P := QA) (Q := QM) hi h
  let b : (sectionsWith π a QA : SSet.{u}) _⦋0⦌ := sectionsWithVertex ψ hψ hQ
  let f : (sectionsExtending π m i QM ψ : SSet.{u}) ⟶ (sectionsWith π m QM : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  have hf : Subcomplex.range f ≤ fibre ρ b := range_le_fibre _ _ _ (by
    rw [← cancel_mono (sectionsWith π a QA).ι, Category.assoc, sectionsPrecomposition_ι, const_comp]
    exact (congrArg (Subcomplex.homOfLE inf_le_right ≫ ·) (fibre_ι_comp
      ((MonoidalClosed.pre i).app E) (homVertexEquiv A E ψ))).trans (comp_const _ _))
  have hg : Subcomplex.range ((fibre ρ b).ι ≫ (sectionsWith π m QM).ι) ≤
      sectionsExtending π m i QM ψ := le_inf (by
    rintro d _ ⟨x, rfl⟩
    exact x.1.2) (range_le_fibre _ _ _ (by
      rw [Category.assoc, ← sectionsPrecomposition_ι hi h, ← Category.assoc, fibre_ι_comp,
        const_comp]
      rfl))
  exact ⟨⟨Subcomplex.lift f hf, Subcomplex.lift _ hg, rfl, rfl⟩, rfl⟩

/-- Restriction along `k` carries the sections that restrict to `ψ` to those that restrict to
`l ≫ ψ`. -/
theorem exists_hom_sectionsExtending {j : B ⟶ P} {k : P ⟶ M} {l : B ⟶ A} (w : j ≫ k = l ≫ i)
    {p : P ⟶ S} (hk : k ≫ m = p) {QP : (P ⟶ E) → Prop}
    (hMP : ∀ G : M ⟶ E, G ≫ π = m → QM G → QP (k ≫ G)) (ψ : A ⟶ E) :
    ∃ R : (sectionsExtending π m i QM ψ : SSet.{u}) ⟶ sectionsExtending π p j QP (l ≫ ψ),
      R ≫ (sectionsExtending π p j QP (l ≫ ψ)).ι =
        (sectionsExtending π m i QM ψ).ι ≫ (MonoidalClosed.pre k).app E := by
  have h₁ : (sectionsExtending π m i QM ψ).ι ≫ (MonoidalClosed.pre k).app E =
      (Subcomplex.homOfLE inf_le_left ≫ sectionsPrecomposition (π := π) hk hMP) ≫
        (sectionsWith π p QP).ι := by
    rw [Category.assoc, sectionsPrecomposition_ι]
    rfl
  have h₂ : (sectionsExtending π m i QM ψ).ι ≫ (MonoidalClosed.pre i).app E =
      SSet.const (homVertexEquiv A E ψ) :=
    (congrArg (Subcomplex.homOfLE inf_le_right ≫ ·) (fibre_ι_comp
      ((MonoidalClosed.pre i).app E) (homVertexEquiv A E ψ))).trans (comp_const _ _)
  refine ⟨Subcomplex.lift _ (le_inf ?_ (range_le_fibre _ _ _ ?_)), Subcomplex.lift_ι _ _⟩
  · rw [h₁]
    rintro d _ ⟨x, rfl⟩
    exact ((Subcomplex.homOfLE inf_le_left ≫ sectionsPrecomposition (π := π) hk hMP).app d x).2
  · have h := congrArg (fun f => (MonoidalClosed.pre f).app E) w
    simp only [MonoidalClosed.pre_map, NatTrans.comp_app] at h
    rw [Category.assoc, h, ← Category.assoc, h₂, const_comp, HigherCat.pre_app_homVertexEquiv]

/-- **Equivalences of sections restrict to those that extend a given one.**  Let restriction along
`k` and along `l` be equivalences for the sections over `M` and over its subset `A`.  Then so is
restriction along `k` for the sections over `M` that are given on `A`. -/
theorem isEquivalence_sectionsExtending [InnerFibration π] [Quasicategory S] [Mono i] {j : B ⟶ P}
    [Mono j] {k : P ⟶ M} {l : B ⟶ A} (w : j ≫ k = l ≫ i) {p : P ⟶ S} {b : B ⟶ S} (hi : i ≫ m = a)
    (hk : k ≫ m = p) (hl : l ≫ a = b) {QP : (P ⟶ E) → Prop} {QB : (B ⟶ E) → Prop}
    (hM : ∀ F G : M ⟶ E, AreNaturallyEquivalentOver π F G → QM F → QM G)
    (hP : ∀ F G : P ⟶ E, AreNaturallyEquivalentOver π F G → QP F → QP G)
    (hMA : ∀ G : M ⟶ E, G ≫ π = m → QM G → QA (i ≫ G))
    (hPB : ∀ G : P ⟶ E, G ≫ π = p → QP G → QB (j ≫ G))
    {hMP : ∀ G : M ⟶ E, G ≫ π = m → QM G → QP (k ≫ G)}
    {hAB : ∀ G : A ⟶ E, G ≫ π = a → QA G → QB (l ≫ G)}
    (ek : IsEquivalence (sectionsPrecomposition (π := π) hk hMP))
    (el : IsEquivalence (sectionsPrecomposition (π := π) hl hAB))
    {ψ : A ⟶ E} (hψ : ψ ≫ π = a) (hQ : QA ψ)
    {R : (sectionsExtending π m i QM ψ : SSet.{u}) ⟶ sectionsExtending π p j QP (l ≫ ψ)}
    (hR : R ≫ (sectionsExtending π p j QP (l ≫ ψ)).ι =
      (sectionsExtending π m i QM ψ).ι ≫ (MonoidalClosed.pre k).app E) : IsEquivalence R := by
  have hj : j ≫ p = b := by rw [← hk, ← Category.assoc, w, Category.assoc, hi, hl]
  obtain ⟨e, he⟩ := exists_sectionsExtending_iso hi hMA hψ hQ
  obtain ⟨e', he'⟩ := exists_sectionsExtending_iso (π := π) hj hPB (ψ := l ≫ ψ)
    (by rw [Category.assoc, hψ, hl]) (hAB ψ hψ hQ)
  have hsq : sectionsPrecomposition (π := π) hk hMP ≫ sectionsPrecomposition (π := π) hj hPB =
      sectionsPrecomposition (π := π) hi hMA ≫ sectionsPrecomposition (π := π) hl hAB := by
    rw [← cancel_mono (sectionsWith π b QB).ι]
    simp only [Category.assoc, sectionsPrecomposition_ι, sectionsPrecomposition_ι_assoc]
    refine congrArg ((sectionsWith π m QM).ι ≫ ·) ?_
    have h := congrArg (fun f => (MonoidalClosed.pre f).app E) w
    simpa only [MonoidalClosed.pre_map, NatTrans.comp_app] using h
  have key := isEquivalence_fibre_of_square (isIsofibration_sectionsPrecomposition hi hMA hM)
    (isIsofibration_sectionsPrecomposition hj hPB hP) ek el hsq
    (b := sectionsWithVertex ψ hψ hQ) (b' := sectionsWithVertex (l ≫ ψ)
      (by rw [Category.assoc, hψ, hl]) (hAB ψ hψ hQ))
    (Subtype.ext (HigherCat.pre_app_homVertexEquiv l E ψ)) (φ := e.inv ≫ R ≫ e'.hom) (by
      rw [← cancel_mono (sectionsWith π p QP).ι]
      simp only [Category.assoc, he', hR, sectionsPrecomposition_ι]
      rw [← he, Category.assoc, Category.assoc, e.inv_hom_id_assoc])
  have h' := key.iso_comp_iso e e'.symm
  simpa using h'

end InfinityCat
