import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.StalkExtension
import Mathlib.AlgebraicGeometry.SpreadingOut

/-!
# Automorphisms of a component extended by the identity

An automorphism of a component of a nodal curve that fixes the points on the other components
extends to the curve near each of these points, and by the identity elsewhere. These extensions
agree at all points, so they can be glued.

## Main results

* `FurtherNotions.StableMap.exists_extension_iso`
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing

noncomputable section

namespace FurtherNotions.StableMap

/-- Two morphisms of an open subscheme to a separated scheme that agree on a morphism agree at the
points in the closure of its image. -/
theorem apply_eq_of_mem_closure {T U X Y : Scheme.{0}} [Y.IsSeparated] {f g : U ⟶ Y} {t : T ⟶ U}
    (h : t ≫ f = t ≫ g) (j : U ⟶ X) [IsOpenImmersion j] {u : U}
    (hu : j u ∈ closure (Set.range (t ≫ j))) : f u = g u := by
  have h1 : Set.range t ⊆ Set.range (Limits.equalizer.ι f g) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨Limits.equalizer.lift t h a, by
      rw [← Scheme.Hom.comp_apply, Limits.equalizer.lift_ι]⟩
  have hu' : u ∈ closure (Set.range t) := by
    rw [j.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage,
      ← Set.range_comp]
    exact hu
  obtain ⟨w, rfl⟩ := closure_minimal h1
    (Limits.equalizer.ι f g).isClosedEmbedding.isClosed_range hu'
  rw [← Scheme.Hom.comp_apply, Limits.equalizer.condition, Scheme.Hom.comp_apply]

variable {C E : Scheme.{0}} (i : E ⟶ C) {p : C ⟶ Spec (.of ℂ)} [IsProper p]
  (hp : ∀ x, HasAxesChart p x) [IsIntegral E] [IsClosedImmersion i]
  (hi : Set.range i ∈ irreducibleComponents C)

include hp hi

/-- An endomorphism of a component extends to the curve near a point on another component that it
fixes. -/
theorem exists_extension_of_mem_specialPoints {e : E ⟶ E} (he : e ≫ i ≫ p = i ≫ p) {y : E}
    (hy : y ∈ specialPoints i) (hey : e y = y) :
    ∃ (U : C.Opens) (f : U.toScheme ⟶ C), i y ∈ U ∧ f ≫ p = U.ι ≫ p ∧
      ∀ u : U.toScheme, (∀ z, U.ι u = i z → f u = i (e z)) ∧
        (U.ι u ∉ Set.range i → f u = U.ι u) := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have : C.IsSeparated := ⟨by rw [← Limits.terminal.comp_from p]; infer_instance⟩
  have := noetherianSpace_of_isProper p
  obtain ⟨φ, h1, h2, h3⟩ := exists_stalkHom i hp hi he hy hey
  obtain ⟨V, hyV, f, hf, hfp⟩ := spread_out_of_isGermInjective' p p
    (Spec.map φ ≫ C.fromSpecStalk (i y)) (by rw [Category.assoc, h3])
  have hfin : {Z ∈ irreducibleComponents C | i y ∉ Z}.Finite :=
    NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
  let W : C.Opens := ⟨(⋃ Z ∈ {Z ∈ irreducibleComponents C | i y ∉ Z}, Z)ᶜ,
    (hfin.isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1).isOpen_compl⟩
  have hW {x : C} : x ∈ W ↔ ∀ Z ∈ irreducibleComponents C, x ∈ Z → i y ∈ Z := by
    refine Set.mem_compl_iff _ _ |>.trans ?_
    simp only [Set.mem_iUnion, Set.mem_sep_iff, exists_prop, not_exists, not_and]
    exact forall_congr' fun Z => ⟨fun h hZ hx => by_contra fun h1 => h ⟨hZ, h1⟩ hx,
      fun h hZ hx => hZ.2 (h hZ.1 hx)⟩
  have hv (u : (V ⊓ W).toScheme) : V.ι (C.homOfLE inf_le_left u) = (V ⊓ W).ι u := by
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  refine ⟨V ⊓ W, C.homOfLE inf_le_left ≫ f, ⟨hyV, hW.2 fun _ _ h => h⟩, ?_,
    fun u => ⟨fun z hz => ?_, fun hu => ?_⟩⟩
  · rw [Category.assoc, hfp, Scheme.homOfLE_ι_assoc]
  · have hyV' : y ∈ i ⁻¹ᵁ V := hyV
    obtain ⟨z, rfl⟩ : z ∈ Set.range (i ⁻¹ᵁ V).ι := by
      rw [Scheme.Opens.range_ι]
      change i z ∈ V
      rw [← hz]
      exact u.2.1
    have ht : (i ⁻¹ᵁ V).fromSpecStalkOfMem y hyV' ≫ (i ∣_ V) =
        Spec.map (i.stalkMap y) ≫ V.fromSpecStalkOfMem (i y) hyV := by
      rw [← cancel_mono V.ι]
      simp
    have h4 := apply_eq_of_mem_closure (f := (i ∣_ V) ≫ f) (g := (i ⁻¹ᵁ V).ι ≫ e ≫ i)
      (t := (i ⁻¹ᵁ V).fromSpecStalkOfMem y hyV') (by
        rw [reassoc_of% ht, ← hf, h1, Scheme.Opens.fromSpecStalkOfMem_ι_assoc]) (i ⁻¹ᵁ V).ι
      (u := z) (by
        rw [Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.range_fromSpecStalk]
        exact closure_mono (Set.singleton_subset_iff.2 (genericPoint_specializes y))
          (by rw [genericPoint_closure]; trivial))
    have h5 : (i ∣_ V) z = C.homOfLE inf_le_left u := V.ι.isOpenEmbedding.injective (by
      rw [hv, hz, ← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply])
    rw [Scheme.Hom.comp_apply, ← h5, ← Scheme.Hom.comp_apply, h4, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply]
  · obtain ⟨Z, hZ, huZ⟩ : ∃ Z ∈ irreducibleComponents C, (V ⊓ W).ι u ∈ Z :=
      ⟨_, irreducibleComponent_mem_irreducibleComponents _, mem_irreducibleComponent⟩
    obtain ⟨q, hq, hqZ⟩ := exists_closure_fromSpecStalk_eq hZ (hW.1 u.2.2 Z hZ huZ)
    have hqi : q.asIdeal ≠ RingHom.ker (i.stalkMap y).hom := fun h => hu (by
      have h4 : q = stalkKernel i y := PrimeSpectrum.ext h
      rwa [← hqZ, h4, fromSpecStalk_stalkKernel, closure_image_genericPoint] at huZ)
    let m : C.presheaf.stalk (i y) ⟶ .of (C.presheaf.stalk (i y) ⧸ q.asIdeal) :=
      CommRingCat.ofHom (Ideal.Quotient.mk q.asIdeal)
    have hm : φ ≫ m = m := by
      ext s
      exact Ideal.Quotient.eq.2 (h2 _ hq hqi s)
    have h4 := apply_eq_of_mem_closure (f := f) (g := V.ι)
      (t := Spec.map m ≫ V.fromSpecStalkOfMem (i y) hyV) (by
        rw [Category.assoc, ← hf, ← Spec.map_comp_assoc, hm, Category.assoc,
          Scheme.Opens.fromSpecStalkOfMem_ι]) V.ι
      (u := C.homOfLE inf_le_left u) (by
        rw [hv, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
        refine closure_mono (Set.singleton_subset_iff.2 ?_) (hqZ.ge huZ)
        have : q.asIdeal.IsPrime := q.2
        let b : Spec (.of (C.presheaf.stalk (i y) ⧸ q.asIdeal)) := (⊥ : PrimeSpectrum _)
        have hb : Spec.map m b = q := PrimeSpectrum.ext (Ideal.mk_ker (I := q.asIdeal))
        exact ⟨b, by rw [Scheme.Hom.comp_apply, hb]⟩)
    rw [Scheme.Hom.comp_apply, h4, hv]

/-- An endomorphism of a component that fixes the points on other components extends to the curve
near each point. -/
theorem exists_local_extension {e : E ⟶ E} (he : e ≫ i ≫ p = i ≫ p)
    (h : ∀ y ∈ specialPoints i, e y = y) (x : C) :
    ∃ (U : C.Opens) (f : U.toScheme ⟶ C), x ∈ U ∧ f ≫ p = U.ι ≫ p ∧
      ∀ u : U.toScheme, (∀ z, U.ι u = i z → f u = i (e z)) ∧
        (U.ι u ∉ Set.range i → f u = U.ι u) := by
  have := isReduced_of_hasAxesChart hp
  have := noetherianSpace_of_isProper p
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hx
    by_cases hy : y ∈ specialPoints i
    · exact exists_extension_of_mem_specialPoints i hp hi he hy (h y hy)
    · have hfin : {Z ∈ irreducibleComponents C | Z ≠ Set.range i}.Finite :=
        NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
      let W : C.Opens := ⟨(⋃ Z ∈ {Z ∈ irreducibleComponents C | Z ≠ Set.range i}, Z)ᶜ,
        (hfin.isClosed_biUnion fun Z hZ =>
          isClosed_of_mem_irreducibleComponents Z hZ.1).isOpen_compl⟩
      have hW {x : C} : x ∈ W ↔ ∀ Z ∈ irreducibleComponents C, x ∈ Z → Z = Set.range i := by
        refine Set.mem_compl_iff _ _ |>.trans ?_
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
        exact forall_congr' fun Z => ⟨fun h hZ hx => by_contra fun h1 => h ⟨hZ, h1⟩ hx,
          fun h hZ hx => hZ.2 (h hZ.1 hx)⟩
      have hWi {x : C} (hx : x ∈ W) : x ∈ Set.range i :=
        (hW.1 hx _ (irreducibleComponent_mem_irreducibleComponents x)
          mem_irreducibleComponent).le mem_irreducibleComponent
      have hι (z : (i ⁻¹ᵁ W).toScheme) : W.ι ((i ∣_ W) z) = i ((i ⁻¹ᵁ W).ι z) := by
        rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
      have : Surjective (i ∣_ W) := ⟨fun w => by
        obtain ⟨z, hz⟩ := hWi w.2
        obtain ⟨z, rfl⟩ : z ∈ Set.range (i ⁻¹ᵁ W).ι := by
          rw [Scheme.Opens.range_ι]
          change i z ∈ W
          rw [hz]
          exact w.2
        exact ⟨z, W.ι.isOpenEmbedding.injective ((hι z).trans hz)⟩⟩
      have := isIso_of_isClosedImmersion_of_surjective (i ∣_ W)
      refine ⟨W, inv (i ∣_ W) ≫ (i ⁻¹ᵁ W).ι ≫ e ≫ i, hW.2 fun Z hZ hyZ => by_contra fun hZi =>
        hy ⟨Z, hZ, hZi, hyZ⟩, ?_, fun u => ⟨fun z hz => ?_, fun hu => (hu (hWi u.2)).elim⟩⟩
      · simp only [Category.assoc, he, IsIso.inv_comp_eq, morphismRestrict_ι_assoc]
      · obtain ⟨u, rfl⟩ := (i ∣_ W).surjective u
        rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id_assoc, Scheme.Hom.comp_apply,
          i.isClosedEmbedding.injective ((hι u).symm.trans hz), Scheme.Hom.comp_apply]
  · exact ⟨⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩, Scheme.Opens.ι _, hx,
      rfl, fun u => ⟨fun z hz => (u.2 ⟨z, hz.symm⟩).elim, fun _ => rfl⟩⟩

/-- An endomorphism of a component that fixes the points on other components is extended by the
identity. -/
theorem exists_extension_hom {e : E ⟶ E} (he : e ≫ i ≫ p = i ≫ p)
    (h : ∀ y ∈ specialPoints i, e y = y) :
    ∃ d : C ⟶ C, d ≫ p = p ∧ (∀ z, d (i z) = i (e z)) ∧ ∀ x ∉ Set.range i, d x = x := by
  have := isReduced_of_hasAxesChart hp
  choose U f hxU hf hfU using exists_local_extension i hp hi he h
  let 𝒰 := C.openCoverOfIsOpenCover U (.mk (eq_top_iff.2 fun x _ =>
    TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxU x⟩))
  have hfU' (x y) (u : (U x).toScheme) (v : (U y).toScheme) (huv : (U x).ι u = (U y).ι v) :
      f x u = f y v := by
    by_cases hu : (U x).ι u ∈ Set.range i
    · obtain ⟨z, hz⟩ := hu
      rw [(hfU x u).1 z hz.symm, (hfU y v).1 z (huv.symm.trans hz.symm)]
    · rw [(hfU x u).2 hu, (hfU y v).2 (huv ▸ hu), huv]
  have hcomp (x y : C) : Limits.pullback.fst (U x).ι (U y).ι ≫ f x =
      Limits.pullback.snd (U x).ι (U y).ι ≫ f y := by
    have : IsReduced (Limits.pullback (U x).ι (U y).ι) :=
      isReduced_of_isOpenImmersion (Limits.pullback.fst _ _ ≫ (U x).ι)
    have : LocallyOfFiniteType ((Limits.pullback.fst (U x).ι (U y).ι ≫ f x) ≫ p) := by
      rw [Category.assoc, hf]
      infer_instance
    refine ext_of_apply_eq p Set.univ isClosed_univ.isLocallyClosed dense_univ (fun w _ _ => ?_) ?_
    · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact hfU' x y _ _ congr($(Limits.pullback.condition (f := (U x).ι) (g := (U y).ι)) w)
    · rw [Category.assoc, Category.assoc, hf, hf, Limits.pullback.condition_assoc]
  let d : C ⟶ C := 𝒰.glueMorphisms f hcomp
  have hd (x) : (U x).ι ≫ d = f x := 𝒰.ι_glueMorphisms f hcomp x
  have hdx (x : C) : ∃ u : (U x).toScheme, (U x).ι u = x ∧ d x = f x u := by
    obtain ⟨u, hu⟩ : x ∈ Set.range (U x).ι := by
      rw [Scheme.Opens.range_ι]
      exact hxU x
    exact ⟨u, hu, by rw [← hd, Scheme.Hom.comp_apply, hu]⟩
  refine ⟨d, 𝒰.hom_ext _ _ fun x => ?_, fun z => ?_, fun x hx => ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (congr($(hd x) ≫ p).trans (hf x))
  · obtain ⟨u, hu, h1⟩ := hdx (i z)
    exact h1.trans ((hfU _ u).1 z hu)
  · obtain ⟨u, hu, h1⟩ := hdx x
    exact h1.trans (((hfU _ u).2 (hu.symm ▸ hx)).trans hu)

/-- **An automorphism of a component that fixes the points on the other components** is extended by
the identity. -/
theorem exists_extension_iso {e : E ≅ E} (he : e.hom ≫ i ≫ p = i ≫ p)
    (h : ∀ y ∈ specialPoints i, e.hom y = y) :
    ∃ d : C ≅ C, d.hom ≫ p = p ∧ i ≫ d.hom = e.hom ≫ i ∧ ∀ x ∉ Set.range i, d.hom x = x := by
  have := isReduced_of_hasAxesChart hp
  obtain ⟨d, hd, hdi, hdx⟩ := exists_extension_hom i hp hi he h
  obtain ⟨d', hd', hdi', hdx'⟩ := exists_extension_hom i hp hi (e := e.inv)
    (by rw [e.inv_comp_eq, he]) fun y hy => by
      conv_lhs => rw [← h y hy]
      simp
  have hinv {d d' : C ⟶ C} {a b : E ⟶ E} (hab : a ≫ b = 𝟙 E) (hd : d ≫ p = p) (hd' : d' ≫ p = p)
      (hdi : ∀ z, d (i z) = i (a z)) (hdi' : ∀ z, d' (i z) = i (b z))
      (hdx : ∀ x ∉ Set.range i, d x = x) (hdx' : ∀ x ∉ Set.range i, d' x = x) : d ≫ d' = 𝟙 C := by
    have h1 : (d ≫ d') ≫ p = p := by rw [Category.assoc, hd', hd]
    have : LocallyOfFiniteType ((d ≫ d') ≫ p) := h1.symm ▸ inferInstance
    refine ext_of_apply_eq p Set.univ isClosed_univ.isLocallyClosed dense_univ (fun x _ _ => ?_)
      (by rw [h1, Category.id_comp])
    rw [Scheme.Hom.comp_apply]
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z, rfl⟩ := hx
      rw [hdi, hdi']
      exact congrArg i congr($hab z)
    · rw [hdx x hx, hdx' x hx]
      rfl
  refine ⟨⟨d, d', hinv e.hom_inv_id hd hd' hdi hdi' hdx hdx',
    hinv e.inv_hom_id hd' hd hdi' hdi hdx' hdx⟩, hd, ?_, hdx⟩
  have : LocallyOfFiniteType ((i ≫ d) ≫ p) := by
    rw [Category.assoc, hd]
    infer_instance
  refine ext_of_apply_eq p Set.univ isClosed_univ.isLocallyClosed dense_univ (fun z _ _ => ?_)
    (by rw [Category.assoc, hd, Category.assoc, he])
  rw [Scheme.Hom.comp_apply, hdi, Scheme.Hom.comp_apply]

end FurtherNotions.StableMap
