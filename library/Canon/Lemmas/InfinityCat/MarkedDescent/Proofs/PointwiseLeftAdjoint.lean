import Canon.Bridge.Proofs.InfinityCat.Presheaves.InitialUniversal
import Canon.Lemmas.InfinityCat.MarkedDescent.LeftFibrationSections
import Canon.Lemmas.InfinityCat.MarkedDescent.Slices
import Canon.Lemmas.InfinityCat.MarkedDescent.ValuedSections
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalPairs
import Canon.Lemmas.InfinityCat.Proofs.LeftAdjointOntoFull
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# A left adjoint of restriction of coCartesian sections, found on the slices

Let `q : E ⟶ S` be a coCartesian fibration, `v : K ⟶ S`, `A` a simplicial subset of the
quasicategory `K` and `P` a family of sets of objects, closed under coCartesian transport.  Suppose
that on every slice of `K` under a vertex the sections with values in `P` restrict essentially
surjectively to the part over `A` and that the mapping spaces out of them are unchanged.  Then
restriction to `A` has a fully faithful left adjoint, with essential image the sections with
values in `P`.

The sections with values in `P` are the sections of a coCartesian fibration over `K`, and the
morphisms from one of them to any section are the sections of a left fibration over `K`.  Both
kinds of sections descend along `A ⊆ K` because they do on the slices.

## Main results

* `InfinityCat.MarkedPair.exists_isLeftAdjoint_restriction_of_forall_slice`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S K C C' : SSet.{u}} {q : E ⟶ S}

/-- Restriction of sections along `r` is a homotopy equivalence on the mapping space between two
restricted sections exactly when restriction along `r` is a weak equivalence on the sections of
the arrows between their values. -/
theorem isHomotopyEquivalence_mapSpaceMap_restriction_iff (hq : IsCoCartesianFibration q)
    {u : C ⟶ K} (r : C' ⟶ C) {w : C ⟶ S} {w' : C' ⟶ S} (h : r ≫ w = w') {X X' : K ⟶ E}
    (hp : SSet.leftFibrations (sectionArrows.proj q X X')) (a b : (sectionsOver q w) _⦋0⦌)
    (ha : InfinityCat.sectionsAt.value q _ _ a = u ≫ X)
    (hb : InfinityCat.sectionsAt.value q _ _ b = u ≫ X') :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (restriction q r h) a b) ↔
      HigherCat.IsWeakEquivalence
        (mapOver.precomp r (rfl : r ≫ u = r ≫ u) (sectionArrows.proj q X X')) := by
  have hval : ∀ {c : (sectionsOver q w) _⦋0⦌} {Y : K ⟶ E},
      InfinityCat.sectionsAt.value q _ _ c = u ≫ Y →
      InfinityCat.sectionsAt.value q (fst C' (Δ[0] : SSet.{u}) ≫ w')
        (stdSimplex.obj₀Equiv.symm 0) ((restriction q r h).app _ c) = (r ≫ u) ≫ Y := fun hc => by
    rw [value_restriction, hc, Category.assoc]
  obtain ⟨φ, hφ⟩ := InfinityCat.sectionsAt.exists_mapSpaceIso u _ _ ha hb
  obtain ⟨ψ, hψ⟩ := InfinityCat.sectionsAt.exists_mapSpaceIso (r ≫ u) _ _ (hval ha) (hval hb)
  have hR := restriction_family (q := q) r h
  rw [sectionFamily_eq_family, sectionFamily_eq_family] at hR
  have hsq := InfinityCat.sectionsAt.mapSpaceMap_comp_precomp (rfl : r ≫ u = r ≫ u) hR φ
    (by simpa only [Category.id_comp] using hφ (𝟙 _)) ψ (hψ _)
  have := quasicategory_sectionsOver hq.1 w
  have := quasicategory_sectionsOver hq.1 w'
  have := hp.kanComplex_mapOver u
  have := hp.kanComplex_mapOver (r ≫ u)
  refine ⟨fun he => IsHomotopyEquivalence.isWeakEquivalence
    (IsHomotopyEquivalence.of_arrow_iso he φ ψ hsq), fun he => ?_⟩
  rw [← Iso.eq_comp_inv] at hsq
  rw [hsq]
  exact MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
    (((HigherCat.isWeakEquivalence_of_isIso φ.hom).comp he).comp
      (HigherCat.isWeakEquivalence_of_isIso ψ.inv))

variable [Quasicategory S] [Quasicategory K] (hq : IsCoCartesianFibration q) {v : K ⟶ S}
  {P : K _⦋0⦌ → Set (E _⦋0⦌)}
  (hP : ∀ (h : K _⦋1⦌) (e : E _⦋1⦌), IsCoCartesianEdge q e → q.app _ e = v.app _ h →
    E.δ 1 e ∈ P (K.δ 1 h) → E.δ 0 e ∈ P (K.δ 0 h))
include hq hP

omit [Quasicategory S] in
/-- Sections with values in `P` descend along `r` if restriction along `r` is essentially
surjective on them and does not change the mapping spaces out of them. -/
theorem descends_valuesFamilyProj {u : C ⟶ K} (r : C' ⟶ C) {w : C ⟶ S} {w' : C' ⟶ S}
    (hw : u ≫ v = w) (h : r ≫ w = w')
    (hsurj : ∀ s ∈ valuesIn q P (r ≫ u) w', ∃ t ∈ valuesIn q P u w,
      ∃ e : Edge ((restriction q r h).app _ t) s, IsInvertibleEdge e)
    (hff : ∀ t ∈ valuesIn q P u w, ∀ M,
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (restriction q r h) t M)) :
    Descends (valuesFamilyProj q v P) u r := by
  obtain ⟨ψ, hψ⟩ := exists_iso_valuesIn hq hP u hw
  obtain ⟨ψ', hψ'⟩ := exists_iso_valuesIn hq hP (r ≫ u) (show (r ≫ u) ≫ v = w' by
    rw [Category.assoc, hw, h])
  have hp := isCoCartesianFibration_valuesFamilyProj (v := v) (P := P) hq hP
  have := quasicategory_sectionsOver hp.1 u
  have := quasicategory_sectionsOver hp.1 (r ≫ u)
  have := quasicategory_sectionsOver hq.1 w
  have := quasicategory_sectionsOver hq.1 w'
  let T := fullSubcomplex (sectionsOver q w) (valuesIn q P u w)
  let T' := fullSubcomplex (sectionsOver q w') (valuesIn q P (r ≫ u) w')
  let R : (T : SSet.{u}) ⟶ (T' : SSet.{u}) := Subcomplex.lift (T.ι ≫ restriction q r h)
    (range_le_fullSubcomplex _ fun x =>
      restriction_app_mem_valuesIn r h ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  have hR : R ≫ T'.ι = T.ι ≫ restriction q r h := Subcomplex.lift_ι _ _
  have hsq : restriction (valuesFamilyProj q v P) r rfl ≫ ψ'.hom = ψ.hom ≫ R := by
    rw [← cancel_mono T'.ι, Category.assoc, Category.assoc, hR, ← Category.assoc ψ.hom]
    exact restriction_comp_valuesIn r rfl h hψ hψ'
  have hRe : IsEquivalence R := by
    refine isEquivalence_of_isFullyFaithful_of_essSurj (isFullyFaithful_iff.2 fun x y => ?_)
      fun d => ?_
    · refine MapSpace.isHomotopyEquivalence_of_comp _ (mapSpaceMap T'.ι _ _)
        (isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι _) _ _) ?_
      rw [← mapSpaceMap_comp]
      have key : ∀ {f : (T : SSet.{u}) ⟶ sectionsOver q w'}, f = T.ι ≫ restriction q r h →
          InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap f x y) := by
        rintro f rfl
        rw [mapSpaceMap_comp]
        exact MapSpace.isHomotopyEquivalence_comp
          (isFullyFaithful_iff.1 (isFullyFaithful_fullSubcomplex_ι _) x y)
          (hff _ ((vertex_mem_fullSubcomplex_iff _).1 x.2) _)
      exact key hR
    · obtain ⟨t, ht, e, he⟩ := hsurj d.1 ((vertex_mem_fullSubcomplex_iff _).1 d.2)
      let t' : (T : SSet.{u}) _⦋0⦌ := ⟨t, (vertex_mem_fullSubcomplex_iff _).2 ht⟩
      refine ⟨t', Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e
          ((vertex_mem_fullSubcomplex_iff _).1 (R.app _ t').2)
          ((vertex_mem_fullSubcomplex_iff _).1 d.2)⟩
        (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), ?_⟩
      exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
        (isInvertibleEdge_fullSubcomplex _ (isInvertibleEdge_of_edge_eq (f := e) rfl he))
  refine IsEquivalence.of_comp_right (isEquivalence_of_isIso ψ'.hom) ?_
  rw [hsq]
  exact (isEquivalence_of_isIso ψ.hom).comp hRe

omit [Quasicategory S] in
/-- Where sections with values in `P` descend, every such section is a restriction of one, up
to equivalence. -/
theorem exists_edge_restriction_of_descends {u : C ⟶ K} (r : C' ⟶ C) {w : C ⟶ S} {w' : C' ⟶ S}
    (hw : u ≫ v = w) (h : r ≫ w = w') (hd : Descends (valuesFamilyProj q v P) u r)
    {s : (sectionsOver q w') _⦋0⦌} (hs : s ∈ valuesIn q P (r ≫ u) w') :
    ∃ t ∈ valuesIn q P u w, ∃ e : Edge ((restriction q r h).app _ t) s, IsInvertibleEdge e := by
  obtain ⟨ψ, hψ⟩ := exists_iso_valuesIn hq hP u hw
  obtain ⟨ψ', hψ'⟩ := exists_iso_valuesIn hq hP (r ≫ u) (show (r ≫ u) ≫ v = w' by
    rw [Category.assoc, hw, h])
  obtain ⟨-, -, Φ, -, k, k₀, k₁, hk⟩ := id hd
  let T := fullSubcomplex (sectionsOver q w) (valuesIn q P u w)
  let T' := fullSubcomplex (sectionsOver q w') (valuesIn q P (r ≫ u) w')
  let σ := ψ'.inv.app _ (⟨s, (vertex_mem_fullSubcomplex_iff _).2 hs⟩ : (T' : SSet.{u}) _⦋0⦌)
  let f : Edge ((restriction (valuesFamilyProj q v P) r rfl).app _ (Φ.app _ σ)) σ := Edge.mk
    (SSet.yonedaEquiv (lift (SSet.const σ) (𝟙 Δ[1]) ≫ k))
    ((δ_one_component _ _).trans (congrArg
      (fun m : sectionsOver (valuesFamilyProj q v P) (r ≫ u) ⟶ _ => m.app _ σ) k₀))
    ((δ_zero_component _ _).trans (congrArg
      (fun m : sectionsOver (valuesFamilyProj q v P) (r ≫ u) ⟶ _ => m.app _ σ) k₁))
  have hf : IsInvertibleEdge f := isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hk σ)
  have hsq := restriction_comp_valuesIn r rfl h hψ hψ'
  refine ⟨(ψ.hom ≫ T.ι).app _ (Φ.app _ σ),
    (vertex_mem_fullSubcomplex_iff _).1 (ψ.hom.app _ (Φ.app _ σ)).2, ?_⟩
  have h₁ : (ψ'.hom ≫ T'.ι).app _ σ = s := congrArg (fun z : (T' : SSet.{u}) _⦋0⦌ => z.1)
    (ConcreteCategory.congr_hom (NatTrans.congr_app ψ'.inv_hom_id (op ⦋0⦌)) _)
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hsq (op ⦋0⦌)) (Φ.app _ σ)
  exact ⟨(f.map (ψ'.hom ≫ T'.ι)).ofEq h₂ h₁,
    isInvertibleEdge_of_edge_eq (f := f.map (ψ'.hom ≫ T'.ι)) rfl (hf.map _)⟩

omit hq hP [Quasicategory S] [Quasicategory K] in
/-- Every vertex of a simplicial subset lifts to its pullback to the slice under the vertex. -/
theorem exists_vertex_slice_family (A : K.Subcomplex) (a : (A : SSet.{u}) _⦋0⦌) :
    ∃ d, (MappingFamily.toFamily A.ι (altSlice.forget (const a.1 : Δ[0] ⟶ K))).app _ d = a ∧
      (MappingFamily.toBase A.ι (altSlice.forget (const a.1 : Δ[0] ⟶ K)) ≫
        altSlice.forget (const a.1 : Δ[0] ⟶ K)).app _ d = a.1 := by
  let l := altSlice.lift (p := (const a.1 : Δ[0] ⟶ K)) (Z := Δ[0]) (SSet.const a.1) (SSet.const a.1)
    (by simp) (by simp)
  have hl : l ≫ altSlice.forget _ = SSet.const a.1 := altSlice.lift_forget' _ _ _ _
  let s := l.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hs : (altSlice.forget (const a.1 : Δ[0] ⟶ K)).app _ s = a.1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) _).trans (const_app_zero _ _)
  exact ⟨⟨(a, s), hs.symm⟩, rfl, hs⟩

omit [Quasicategory K] in
open MappingFamily in
/-- If sections over the pullbacks to the slices are restrictions of sections with values in `P`,
all sections over `A` have values in `P`. -/
theorem mem_valuesIn_of_forall_slice (A : K.Subcomplex)
    (hext : ∀ (x : K _⦋0⦌)
      (s : (sectionsOver q (toBase A.ι (altSlice.forget (const x : Δ[0] ⟶ K)) ≫
        altSlice.forget (const x : Δ[0] ⟶ K) ≫ v)) _⦋0⦌),
      ∃ t ∈ valuesIn q P (altSlice.forget (const x : Δ[0] ⟶ K)) (altSlice.forget _ ≫ v),
        ∃ e : Edge ((restriction q (toBase A.ι (altSlice.forget (const x : Δ[0] ⟶ K))) rfl).app _ t)
          s, IsInvertibleEdge e)
    {u : (A : SSet.{u}) ⟶ K} (hu : u = A.ι) (s : (sectionsOver q (A.ι ≫ v)) _⦋0⦌) :
    s ∈ valuesIn q P u (A.ι ≫ v) := fun a => by
  subst hu
  obtain ⟨d, hd₁, hd₂⟩ := exists_vertex_slice_family A a
  let y := altSlice.forget (const a.1 : Δ[0] ⟶ K)
  have hy : toFamily A.ι y ≫ A.ι = toBase A.ι y ≫ y := by
    ext Δ z
    exact z.2
  have h : toFamily A.ι y ≫ A.ι ≫ v = toBase A.ι y ≫ y ≫ v :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hy).trans (Category.assoc _ _ _))
  let s' := (restriction q (toFamily A.ι y) h).app _ s
  obtain ⟨t, ht, e, he⟩ := hext a.1 s'
  have hs' := mem_valuesIn_of_isInvertibleEdge hq hP (Category.assoc _ _ _) e he
    (restriction_app_mem_valuesIn (toBase A.ι y) rfl ht) d
  rw [value_restriction] at hs'
  change (InfinityCat.sectionsAt.value q _ _ s).app _ ((toFamily A.ι y).app _ d) ∈
    P ((toBase A.ι y ≫ y).app _ d) at hs'
  rw [show (toFamily A.ι y).app _ d = a from hd₁, show (toBase A.ι y ≫ y).app _ d = a.1 from hd₂]
    at hs'
  exact hs'

open MappingFamily in
/-- **A left adjoint of restriction from the slices**, with essential image the sections with
values in `P`. -/
theorem exists_isLeftAdjoint_restriction_of_forall_slice (A : K.Subcomplex)
    (hext : ∀ (x : K _⦋0⦌)
      (s : (sectionsOver q (toBase A.ι (altSlice.forget (const x : Δ[0] ⟶ K)) ≫
        altSlice.forget (const x : Δ[0] ⟶ K) ≫ v)) _⦋0⦌),
      ∃ t ∈ valuesIn q P (altSlice.forget (const x : Δ[0] ⟶ K)) (altSlice.forget _ ≫ v),
        ∃ e : Edge ((restriction q (toBase A.ι (altSlice.forget (const x : Δ[0] ⟶ K))) rfl).app _ t)
          s, IsInvertibleEdge e)
    (hff : ∀ (x : K _⦋0⦌),
      ∀ t ∈ valuesIn q P (altSlice.forget (const x : Δ[0] ⟶ K)) (altSlice.forget _ ≫ v), ∀ M,
        InfinityFoundations.IsHomotopyEquivalence
          (mapSpaceMap (restriction q (toBase A.ι (altSlice.forget (const x : Δ[0] ⟶ K))) rfl)
            t M)) :
    ∃ L : sectionsOver q (A.ι ≫ v) ⟶ sectionsOver q v,
      IsLeftAdjoint L (restriction q A.ι rfl) ∧ IsFullyFaithful L ∧
        essentialImage L = fullSubcomplex _ (valuesIn q P (𝟙 K) v) := by
  have hd : Descends (valuesFamilyProj q v P) (𝟙 K) A.ι :=
    descends_of_forall_slice (isCoCartesianFibration_valuesFamilyProj hq hP) A.ι fun x => by
      rw [Category.comp_id]
      exact descends_valuesFamilyProj hq hP _ rfl rfl (fun s _ => hext x s) (hff x)
  have := quasicategory_sectionsOver hq.1 v
  have := quasicategory_sectionsOver hq.1 (A.ι ≫ v)
  refine exists_isLeftAdjoint_of_essSurj_of_forall_mem _ _
    (fun e he => mem_valuesIn_of_isInvertibleEdge hq hP (Category.id_comp v) e he)
    (fun s => exists_edge_restriction_of_descends hq hP A.ι (Category.id_comp v) rfl hd
      (mem_valuesIn_of_forall_slice hq hP A hext (Category.comp_id A.ι) s))
    fun t ht M => ?_
  let a := InfinityCat.sectionsAt.value q (fst K (Δ[0] : SSet.{u}) ≫ v)
    (stdSimplex.obj₀Equiv.symm 0) t
  let b := InfinityCat.sectionsAt.value q (fst K (Δ[0] : SSet.{u}) ≫ v)
    (stdSimplex.obj₀Equiv.symm 0) M
  have hp : SSet.leftFibrations (sectionArrows.proj q a b) := sectionArrows.leftFibrations_proj hq
    ((InfinityCat.sectionsAt.value_comp t).trans (InfinityCat.sectionsAt.value_comp M).symm)
    (InfinityCat.sectionsAt.isCoCartesianEdge_value t)
    (InfinityCat.sectionsAt.isCoCartesianEdge_value M)
  have hda : Descends (sectionArrows.proj q a b) (𝟙 K) A.ι :=
    descends_of_forall_slice (SSet.leftFibrations.isCoCartesianFibration hp) A.ι fun x => by
      rw [Category.comp_id]
      refine (descends_iff_isWeakEquivalence_precomp hp _).2
        ((isHomotopyEquivalence_mapSpaceMap_restriction_iff hq _ rfl hp _ _ ?_ ?_).1
          (hff x ((restriction q (altSlice.forget (const x : Δ[0] ⟶ K)) rfl).app _ t) ?_
            ((restriction q (altSlice.forget (const x : Δ[0] ⟶ K)) rfl).app _ M)))
      · exact value_restriction _ _ t
      · exact value_restriction _ _ M
      · have h := restriction_app_mem_valuesIn (altSlice.forget (const x : Δ[0] ⟶ K)) rfl ht
        rwa [Category.comp_id] at h
  exact (isHomotopyEquivalence_mapSpaceMap_restriction_iff hq A.ι rfl hp t M
    (Category.id_comp a).symm (Category.id_comp b).symm).2
    ((descends_iff_isWeakEquivalence_precomp hp A.ι).1 hda)

end InfinityCat.MarkedPair
