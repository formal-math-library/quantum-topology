import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.SectionsFullyFaithfulFibrewise
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.FullyFaithfulOntoFull
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.InfinityCat.SectionEdges
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraAdjunction

/-!
# Fibrewise fully faithful maps act fully faithfully on sections with marked edges

Let `F : X ⟶ Y` be a map of coCartesian fibrations over `B` that preserves coCartesian edges and
is fully faithful on every fibre.  Composition with `F` is fully faithful on the sections over a
map `m : L ⟶ B` that send a given set of edges of `L` to coCartesian edges.

## Main results

* `LanglandsSpectral.exists_fullSubfamily_span`: `F` through a span of trivial fibrations and a
  full subfamily.
* `LanglandsSpectral.isFullyFaithful_sectionsPostcomposition`: the theorem.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat MorphismProperty

noncomputable section

namespace LanglandsSpectral

variable {X Y B L E E' : SSet.{u}}

/-- A trivial fibration whose image property implies the property gives a trivial fibration of
sections with properties. -/
theorem rlp_sectionsPostcomposition {π : E ⟶ B} {π' : E' ⟶ B} {m : L ⟶ B} {g : E ⟶ E'}
    (hg : g ≫ π' = π) (htriv : (monomorphisms SSet.{u}).rlp g) {P : (L ⟶ E) → Prop}
    {Q : (L ⟶ E') → Prop} (hPQ : ∀ t, t ≫ π = m → P t → Q (t ≫ g))
    (hQP : ∀ t, t ≫ π = m → Q (t ≫ g) → P t) :
    (monomorphisms SSet.{u}).rlp (sectionsPostcomposition hg hPQ) := by
  intro A C i hi
  have : Mono i := hi
  refine ⟨fun {σ τ} sq => ?_⟩
  have hΦ : sectionsPostcomposition hg hPQ ≫ (sectionsWith π' m Q).ι =
      (sectionsWith π m P).ι ≫ (ihom L).map g := Subcomplex.lift_ι _ _
  have hl : HasLiftingProperty i ((ihom L).map g) := trivialFibrations_ihom_map htriv L i hi
  have sq' : CommSq (σ ≫ (sectionsWith π m P).ι) i ((ihom L).map g)
      (τ ≫ (sectionsWith π' m Q).ι) :=
    ⟨by rw [Category.assoc, ← hΦ, reassoc_of% sq.w]⟩
  have hG : MonoidalClosed.uncurry sq'.lift ≫ g =
      MonoidalClosed.uncurry (τ ≫ (sectionsWith π' m Q).ι) := by
    rw [← MonoidalClosed.uncurry_natural_right, sq'.fac_right]
  obtain ⟨l, hl'⟩ := exists_hom_sectionsWith (π := π) (m := m) (P := P)
    (MonoidalClosed.uncurry sq'.lift) (by
      refine (congrArg (_ ≫ ·) hg.symm).trans ?_
      rw [← Category.assoc, hG]
      exact uncurry_sections_comp
        (τ ≫ Subcomplex.homOfLE (inf_le_left : sectionsWith π' m Q ≤ sections π' m)))
    fun c => hQP _ (by
      refine (congrArg (_ ≫ ·) hg.symm).trans ?_
      rw [Category.assoc, ← Category.assoc (MonoidalClosed.uncurry sq'.lift) g π', hG,
        ← Category.assoc,
        ← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact (sectionsWith_vertex (τ.app _ c)).1) (by
      rw [Category.assoc, hG, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact (sectionsWith_vertex (τ.app _ c)).2)
  have hl'' := MonoidalClosed.uncurry_injective hl'
  refine ⟨⟨⟨l, (cancel_mono (sectionsWith π m P).ι).1 ?_,
    (cancel_mono (sectionsWith π' m Q).ι).1 ?_⟩⟩⟩
  · rw [Category.assoc, hl'', sq'.fac_left]
  · rw [Category.assoc, hΦ, ← Category.assoc, hl'', sq'.fac_right]

/-- The composite of two compositions of sections. -/
theorem sectionsPostcomposition_comp {E'' : SSet.{u}} {π : E ⟶ B} {π' : E' ⟶ B} {π'' : E'' ⟶ B}
    {m : L ⟶ B} {g : E ⟶ E'} {g' : E' ⟶ E''} (hg : g ≫ π' = π) (hg' : g' ≫ π'' = π')
    {P : (L ⟶ E) → Prop} {Q : (L ⟶ E') → Prop} {R : (L ⟶ E'') → Prop}
    (hPQ : ∀ t, t ≫ π = m → P t → Q (t ≫ g)) (hQR : ∀ t, t ≫ π' = m → Q t → R (t ≫ g'))
    {h : E ⟶ E''} (e : g ≫ g' = h) (hh : h ≫ π'' = π)
    (hPR : ∀ t, t ≫ π = m → P t → R (t ≫ h)) :
    sectionsPostcomposition hg hPQ ≫ sectionsPostcomposition hg' hQR =
      sectionsPostcomposition hh hPR := by
  subst e
  refine (cancel_mono (sectionsWith π'' m R).ι).1 ?_
  simp only [sectionsPostcomposition, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
    Functor.map_comp]

variable {q : Y ⟶ B} {F : X ⟶ Y}

/-- A fibrewise fully faithful map of coCartesian fibrations is a section of a trivial fibration
followed by a trivial fibration onto the full subfamily of its fibrewise image. -/
theorem exists_fullSubfamily_span [Quasicategory B] (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    (hff : ∀ s, InfinityCat.IsFullyFaithful (fibreMap F (rfl : F ≫ q = F ≫ q) s)) :
    ∃ (Z : SSet.{u}) (a : Z ⟶ X)
      (b : Z ⟶ (InfinityCat.fullSubcomplex Y (fibrewiseImage q F) : SSet.{u})) (i : X ⟶ Z),
      (monomorphisms SSet.{u}).rlp a ∧ (monomorphisms SSet.{u}).rlp b ∧
        a ≫ F ≫ q = b ≫ (InfinityCat.fullSubcomplex Y (fibrewiseImage q F)).ι ≫ q ∧ i ≫ a = 𝟙 X ∧
          i ≫ b ≫ (InfinityCat.fullSubcomplex Y (fibrewiseImage q F)).ι = F := by
  have hP := isPushforwardClosed_fibrewiseImage hq hp hF
  have hq' := isCoCartesianFibration_fullSubfamily hq hP
  have hmem : ∀ x, F.app _ x ∈ fibrewiseImage q F := fun x =>
    ⟨(F ≫ q).app _ x, ⟨F.app _ x, (vertex_mem_fibre_iff _ _ _).2 rfl⟩,
      ⟨x, (vertex_mem_fibre_iff _ _ _).2 rfl⟩, rfl, ⟨Iso.refl _⟩⟩
  let G : X ⟶ (InfinityCat.fullSubcomplex Y (fibrewiseImage q F) : SSet.{u}) :=
    Subcomplex.lift F (range_le_fullSubcomplex F hmem)
  have := hq.1
  have := hp.1
  have := hq'.1
  have hG : ∀ e,
      IsCoCartesianEdge (G ≫ (InfinityCat.fullSubcomplex Y (fibrewiseImage q F)).ι ≫ q) e →
      IsCoCartesianEdge ((InfinityCat.fullSubcomplex Y (fibrewiseImage q F)).ι ≫ q)
        (G.app _ e) :=
    fun e he => isCoCartesianEdge_fullSubcomplex_ι_comp q _ _ (hF e he)
  have hfib : ∀ s, IsEquivalence (fibreMap G
      (rfl : G ≫ (InfinityCat.fullSubcomplex Y (fibrewiseImage q F)).ι ≫ q =
        G ≫ (InfinityCat.fullSubcomplex Y (fibrewiseImage q F)).ι ≫ q) s) := fun s => by
    have := quasicategory_fibre q s
    have := quasicategory_fibre ((InfinityCat.fullSubcomplex Y (fibrewiseImage q F)).ι ≫ q) s
    have : Quasicategory
        (fibre (G ≫ (InfinityCat.fullSubcomplex Y (fibrewiseImage q F)).ι ≫ q) s : SSet.{u}) :=
      quasicategory_fibre (F ≫ q) s
    obtain ⟨θ, hθ, hθ'⟩ := exists_isIso_fibre_fullSubfamily q (fibrewiseImage q F) s
    have := InfinityCat.quasicategory_fullSubcomplex (X := (fibre q s : SSet.{u}))
      {x : (fibre q s : SSet.{u}) _⦋0⦌ | x.1 ∈ fibrewiseImage q F}
    let T : Set ((fibre q s : SSet.{u}) _⦋0⦌) := {x | x.1 ∈ fibrewiseImage q F}
    have hT : ∀ x, (fibreMap F (rfl : F ≫ q = F ≫ q) s).app _ x ∈ T := fun x =>
      ⟨s, _, x, rfl, ⟨Iso.refl _⟩⟩
    let M : (fibre (F ≫ q) s : SSet.{u}) ⟶
        (InfinityCat.fullSubcomplex (fibre q s : SSet.{u}) T : SSet.{u}) :=
      Subcomplex.lift (fibreMap F rfl s) (range_le_fullSubcomplex _ hT)
    have hM : IsEquivalence M := by
      refine isEquivalence_of_isFullyFaithful_of_essSurj ?_ fun d => ?_
      · refine isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcomplex_ι T) ?_
        rw [Subcomplex.lift_ι]
        exact hff s
      obtain ⟨s', y', x, hy, hi⟩ := (vertex_mem_fullSubcomplex_iff (P := T) _).1 d.2
      obtain rfl : s' = s := ((vertex_mem_fibre_iff _ _ _).1 y'.2).symm.trans
        ((congrArg (q.app _) hy).trans ((vertex_mem_fibre_iff _ _ _).1 d.1.2))
      obtain rfl : y' = d.1 := Subtype.ext hy
      obtain ⟨i⟩ := vertexIso_fullSubcomplex (a := M.app _ x) (b := d) hi
      obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
      exact ⟨x, e, he⟩
    have e : fibreMap G rfl s ≫ θ = M := by
      refine (cancel_mono (InfinityCat.fullSubcomplex (fibre q s : SSet.{u}) T).ι).1
        ((cancel_mono (fibre q s).ι).1 ?_)
      rw [Category.assoc, Category.assoc, hθ']
      rfl
    exact (isEquivalence_of_isIso_map θ).of_comp_right (e.symm ▸ hM)
  obtain ⟨Z, a, b, i, ha, hb, hab, hia, hib⟩ :=
    exists_trivialFibrations_of_fibrewise_equivalence hq' hp hG hfib
  exact ⟨Z, a, b, i, ha, hb, hab, hia, by rw [← Category.assoc, hib]; exact Subcomplex.lift_ι _ _⟩

/-- **A fibrewise fully faithful map of coCartesian fibrations acts fully faithfully on sections
with marked edges.** -/
theorem isFullyFaithful_sectionsPostcomposition [Quasicategory B] (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    (hff : ∀ s, InfinityCat.IsFullyFaithful (fibreMap F (rfl : F ≫ q = F ≫ q) s))
    {m : L ⟶ B} {S : Set (L _⦋1⦌)} {P : (L ⟶ X) → Prop} {Q : (L ⟶ Y) → Prop}
    (hP : ∀ t, t ≫ F ≫ q = m → (P t ↔ ∀ e ∈ S, IsCoCartesianEdge (F ≫ q) (t.app _ e)))
    (hQ : ∀ t, t ≫ q = m → (Q t ↔ ∀ e ∈ S, IsCoCartesianEdge q (t.app _ e)))
    (hPQ : ∀ t, t ≫ F ≫ q = m → P t → Q (t ≫ F)) :
    InfinityCat.IsFullyFaithful (sectionsPostcomposition (π := F ≫ q) (π' := q) (m := m)
      (P := P) (Q := Q) rfl hPQ) := by
  obtain ⟨Z, a, b, i, ha, hb, hab, hia, hib⟩ := exists_fullSubfamily_span hq hp hF hff
  have hI := isPushforwardClosed_fibrewiseImage hq hp hF
  let j := (InfinityCat.fullSubcomplex Y (fibrewiseImage q F)).ι
  let r : Z ⟶ B := a ≫ F ≫ q
  have := hq.1
  have := hp.1
  have : InnerFibration (j ≫ q) := (isCoCartesianFibration_fullSubfamily hq hI).1
  have : InnerFibration r := ⟨MorphismProperty.comp_mem _ _ _ (fun _ _ l hl => by
    obtain ⟨_, _, _⟩ := hl
    exact ha _ (MorphismProperty.monomorphisms.infer_property _)) hp.1.mem⟩
  have hab' : b ≫ j ≫ q = r := hab.symm
  have hi : i ≫ r = F ≫ q := by rw [reassoc_of% hia]
  have haZ : ∀ e, IsCoCartesianEdge r e ↔ IsCoCartesianEdge (F ≫ q) (a.app _ e) :=
    isCoCartesianEdge_comp_iff_of_rlp ha (F ≫ q)
  have hbZ : ∀ e, IsCoCartesianEdge r e ↔ IsCoCartesianEdge q ((b ≫ j).app _ e) := fun e => by
    rw [← hab', NatTrans.comp_app_apply]
    exact (isCoCartesianEdge_comp_iff_of_rlp hb (j ≫ q) e).trans
      ⟨isCoCartesianEdge_of_fullSubfamily hq hI, isCoCartesianEdge_fullSubcomplex_ι_comp q _ _⟩
  let R : (L ⟶ Z) → Prop := fun t => ∀ e ∈ S, IsCoCartesianEdge r (t.app _ e)
  have hRa : ∀ t, t ≫ r = m → (R t ↔ P (t ≫ a)) := fun t ht => by
    rw [hP _ (by rw [Category.assoc]; exact ht)]
    refine forall₂_congr fun e _ => ?_
    rw [NatTrans.comp_app_apply t a]
    exact haZ _
  have hRb : ∀ t, t ≫ r = m → (R t ↔ Q ((t ≫ b) ≫ j)) := fun t ht => by
    rw [hQ _ (by rw [Category.assoc, Category.assoc, hab', ht])]
    refine forall₂_congr fun e _ => ?_
    rw [Category.assoc, NatTrans.comp_app_apply t (b ≫ j)]
    exact hbZ _
  have hPi : ∀ t, t ≫ F ≫ q = m → P t → R (t ≫ i) := fun t ht h =>
    (hRa _ (by rw [Category.assoc, hi, ht])).2 (by
      rwa [Category.assoc, hia, Category.comp_id])
  let Φi := sectionsPostcomposition (π := F ≫ q) (π' := r) (m := m) (P := P) (Q := R) (G := i)
    hi hPi
  let Φa := sectionsPostcomposition (π := r) (π' := F ≫ q) (m := m) (P := R) (Q := P) (G := a)
    rfl fun t ht => (hRa t ht).1
  let Φb := sectionsPostcomposition (π := r) (π' := j ≫ q) (m := m) (P := R)
    (Q := fun t => Q (t ≫ j)) (G := b) hab' fun t ht => (hRb t ht).1
  let Φj := sectionsPostcomposition (π := j ≫ q) (π' := q) (m := m) (P := fun t => Q (t ≫ j))
    (Q := Q) (G := j) rfl fun _ _ h => h
  have hbdy : ∀ {U V : SSet.{u}} {f : U ⟶ V}, (monomorphisms SSet.{u}).rlp f →
      ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f :=
    fun hf n => hf _ (MorphismProperty.monomorphisms.infer_property _)
  have hΦa : InfinityCat.IsFullyFaithful Φa := (isEquivalence_of_trivialFibration Φa
    (hbdy (rlp_sectionsPostcomposition rfl ha _ fun t ht => (hRa t ht).2))).isFullyFaithful
  have hΦb : InfinityCat.IsFullyFaithful Φb := (isEquivalence_of_trivialFibration Φb
    (hbdy (rlp_sectionsPostcomposition hab' hb _ fun t ht => (hRb t ht).2))).isFullyFaithful
  have hΦi : InfinityCat.IsFullyFaithful Φi := by
    refine isFullyFaithful_of_comp_right hΦa ?_
    rw [show Φi ≫ Φa = 𝟙 _ from (sectionsPostcomposition_comp hi rfl hPi
      (fun t ht => (hRa t ht).1) hia (Category.id_comp _)
      (fun t _ h => (Category.comp_id t).symm ▸ h)).trans ((cancel_mono (sectionsWith _ m P).ι).1
        (by rw [sectionsPostcomposition, Subcomplex.lift_ι, CategoryTheory.Functor.map_id,
          Category.comp_id, Category.id_comp]))]
    exact (isEquivalence_identity _).isFullyFaithful
  have hΦj : InfinityCat.IsFullyFaithful Φj := isFullyFaithful_of_isFullInclusion
    (isFullInclusion_sectionsPostcomposition (isFullInclusion_infinityCat_fullSubcomplex _) Q)
  rw [← sectionsPostcomposition_comp (R := Q) hi (g' := b ≫ j) (π'' := q)
    (hg' := by rw [Category.assoc, hab']) hPi
    (fun t ht h => Category.assoc t b j ▸ (hRb t ht).1 h) hib rfl hPQ,
    ← sectionsPostcomposition_comp hab' rfl (fun t ht => (hRb t ht).1) (fun _ _ h => h) rfl
      (by rw [Category.assoc, hab'])
      (fun t ht h => Category.assoc t b j ▸ (hRb t ht).1 h)]
  exact isFullyFaithful_comp_of_quasicategory hΦi
    (isFullyFaithful_comp_of_quasicategory hΦb hΦj)

end LanglandsSpectral
