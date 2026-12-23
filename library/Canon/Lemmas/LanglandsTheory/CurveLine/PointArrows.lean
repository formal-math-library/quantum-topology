import Canon.Lemmas.Algebra.InvertibleRingEquiv
import Canon.Lemmas.DerivedGeometry.BaseChange.ResolvedPushout
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedEtale
import Canon.Lemmas.DerivedGeometry.SheafValues
import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalModules
import Canon.Lemmas.LanglandsTheory.CurveLine.InvertibleDescent
import Canon.Lemmas.LanglandsTheory.CurveLine.ProjectiveBaseChange

/-!
# Lines along arrows of points

Where the value of a crystal at a point has homology in degree zero alone, an invertible module,
the same holds at the targets of all arrows out of the point.  It holds at a point where it does
at localisations of the point at elements outside each prime.

## Main definitions and results

* `LanglandsTheory.CrystalPoint.IsLineAt`.
* `LanglandsTheory.CrystalPoint.IsLineAt.of_arrow`.
* `LanglandsTheory.CrystalPoint.homologyVanishes_of_localisations`.
* `LanglandsTheory.CrystalPoint.IsLineAt.of_localisations`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.CrystalPoint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- The dg algebra of the point is the resolution of its algebra. -/
theorem algebraOf_dgPoint (z : CrystalPoint X) :
    algebraOf ((dgPoints.algebra X.deRham).app _ (dgPoint z)) = resolvedObj k z.alg :=
  congrArg algebraOf (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Prestack.isPullback_dgPoints X.deRham).lift_snd _ _ (toDeRham_proj X)) (op ⦋0⦌))
    (nerveEquiv.symm z))

/-- The algebra of the dg point of a point. -/
theorem algebra_dgPoint (z : CrystalPoint X) :
    (dgPoints.algebra X.deRham).app _ (dgPoint z) = algebraVertex (resolvedObj k z.alg) :=
  ((congrArg algebraVertex (algebraOf_dgPoint z).symm).trans (algebraVertex_algebraOf _)).symm

/-- The resolved algebra has no homology in positive degrees. -/
theorem homologyVanishes_unit_resolvedObj (R : CommAlgCat.{u} k) {m : ℤ} (hm : 0 < m) :
    (SemifreeModule.unit (resolvedObj k R).1.obj).toDGModule.HomologyVanishes m :=
  (SemifreeModule.homologyVanishes_unit_iff _).2 fun a ha hd =>
    CommDGAlgCat.mem_homogeneousBoundaries.1 (mem_homogeneousBoundaries_resolvedObj R hm.ne'
      ⟨a, CommDGAlgCat.mem_homogeneousCycles.2 ⟨ha, hd⟩⟩)

/-- The arrow of points over dg algebras is that of the map of resolutions. -/
theorem algebra_edgeMk {z w : CrystalPoint X} (f : z ⟶ w) :
    (dgPoints.algebra X.deRham).app _ ((nerve.edgeMk f).map (toDgPoints X)).edge =
      (algebraEdge (R := resolvedObj k z.alg) (S := resolvedObj k w.alg)
        (resolutionMap ((degreeZeroAlgebras k).map f.alg))).edge := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Prestack.isPullback_dgPoints X.deRham).lift_snd _ _ (toDeRham_proj X)) (op ⦋1⦌))
      (nerve.edgeMk f).edge
  have h₂ : (nerveMap (toAlgebra X)).app (op ⦋1⦌) (nerve.edgeMk f).edge =
      ComposableArrows.mk₁ f.alg :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₃ : (nerveMap (resolvedSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ f.alg) =
      ComposableArrows.mk₁ (algebraMapHom (R := resolvedObj k z.alg) (S := resolvedObj k w.alg)
        (resolutionMap ((degreeZeroAlgebras k).map f.alg))) := by
    refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact Subtype.ext rfl
  refine Eq.trans ?_ (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _) h₃)
  refine Eq.trans ?_ (congrArg ((resolvedPoints k).app _) h₂)
  exact h₁

/-- An arrow over a flat map of algebras is flat. -/
theorem isFlat_edgeMk {z w : CrystalPoint X} (f : z ⟶ w) (hf : f.alg.hom.toRingHom.Flat) :
    animatedAlgebras.IsFlat (X.deRham.proj.app _
      (((nerve.edgeMk f).map (toDgPoints X)).map (dgPoints.point X.deRham)).edge) := by
  have h : X.deRham.proj.app _
      (((nerve.edgeMk f).map (toDgPoints X)).map (dgPoints.point X.deRham)).edge =
      (toAnimated k).app _ ((dgPoints.algebra X.deRham).app _
        ((nerve.edgeMk f).map (toDgPoints X)).edge) :=
    ((nerve.edgeMk f).map (toDgPoints X)).edge.2
  rw [h, algebra_edgeMk]
  refine (isFlat_toAnimated_iff _).2 ((congrArg CommDGAlgCat.IsFlatMap
    (simplexMap_algebraEdge _)).mpr ?_)
  exact isFlatMap_resolvedObj f.alg hf

variable (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)

/-- The value of a crystal at a point has homology in degree zero alone, an invertible module. -/
structure IsLineAt (z : CrystalPoint X) : Prop where
  homologyVanishes : ∀ a, ∀ n : ℤ, n ≠ 0 →
    ((valueTuple X.deRham F (dgPoint z)).obj a).toDGModule.HomologyVanishes n
  invertible : Module.Invertible z.alg ((modules F).obj z).module

variable {F}

/-- Such a value is connective. -/
theorem IsLineAt.isConnectiveAt {z : CrystalPoint X} (h : IsLineAt F z) : IsConnectiveAt F z :=
  fun a n hn => h.homologyVanishes a n hn.ne

/-- The module of such a value is invertible over the homology ring of its algebra. -/
theorem IsLineAt.invertible_homology {z : CrystalPoint X} (h : IsLineAt F z) :
    Module.Invertible (CommDGAlgCat.zeroHomology (sheafPair F (dgPoint z)).alg.1)
      ((sheafPair F (dgPoint z)).module.toDGModule.homology 0) :=
  have := h.invertible
  let e : z.alg ≃+* ((modules F).obj z).ring :=
    (CommAlgCat.algEquivOfIso (modulesRingIso F z)).toRingEquiv
  Module.Invertible.of_ringEquiv (A := z.alg) (B := ((modules F).obj z).ring)
    (M := ((modules F).obj z).module) e.symm fun b m =>
      (congrArg (· • m) (e.apply_symm_apply b)).symm

/-- **Lines pass along arrows.** -/
theorem IsLineAt.of_arrow {z w : CrystalPoint X} (f : z ⟶ w) (h : IsLineAt F z) :
    IsLineAt F w := by
  have := h.invertible
  let e := (nerve.edgeMk f).map (toDgPoints X)
  refine ⟨fun a n hn => ?_, (isSemilinearBaseChange_transition F f h.isConnectiveAt).invertible⟩
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact connective_valueTuple_of_edge F (isCoCartesianFibration_moduleFamilyProj k) e
      h.isConnectiveAt a n hn
  obtain ⟨R, S, φ, M, he, hM, hbc⟩ := exists_valueTuple_baseChange e F
  refine (hbc (fun P => P.HomologyVanishes n) fun g h hgh hN => hN.of_maps g h hgh).2 ?_ a
  have hi := h.invertible_homology
  have hR : R = resolvedObj k z.alg ∧ S = resolvedObj k w.alg := by
    have h₁ := SSet.δ_naturality_apply (dgPoints.algebra X.deRham) (n := 0) 1 e.edge
    have h₀ := SSet.δ_naturality_apply (dgPoints.algebra X.deRham) (n := 0) 0 e.edge
    rw [e.src_eq, he, (algebraEdge φ).src_eq] at h₁
    rw [e.tgt_eq, he, (algebraEdge φ).tgt_eq] at h₀
    exact ⟨(show R = algebraOf (algebraVertex R) from rfl).trans
        ((congrArg algebraOf h₁).symm.trans (algebraOf_dgPoint z)),
      (show S = algebraOf (algebraVertex S) from rfl).trans
        ((congrArg algebraOf h₀).symm.trans (algebraOf_dgPoint w))⟩
  have hP : sheafPair F (dgPoint z) = ⟨R, M⟩ :=
    SemifreePair.tuple_injective ((tuple_sheafPair F _).trans hM)
  have hz := h.homologyVanishes
  rw [← tuple_sheafPair, hP] at hz
  rw [hP] at hi
  have := hi
  exact SemifreeModule.homologyVanishes_baseChange_of_projective φ (IsSemifree.deg_eq_bot R.2)
    (fun m hm => hR.1 ▸ homologyVanishes_unit_resolvedObj z.alg hm)
    (fun m hm => hz 0 m hm.ne) (fun m hm => hz 0 m hm.ne')
    (hR.2 ▸ homologyVanishes_unit_resolvedObj w.alg hn)

/-- **Vanishing of homology is seen at localisations.** -/
theorem homologyVanishes_of_localisations {z : CrystalPoint X} {n : ℤ}
    (h : ∀ p : PrimeSpectrum z.alg, ∃ (g : z.alg) (w : CrystalPoint X) (f : z ⟶ w),
      g ∉ p.asIdeal ∧ (letI := f.alg.hom.toRingHom.toAlgebra; IsLocalization.Away g w.alg) ∧
        ∀ b, ((valueTuple X.deRham F (dgPoint w)).obj b).toDGModule.HomologyVanishes n) :
    ∀ a, ((valueTuple X.deRham F (dgPoint z)).obj a).toDGModule.HomologyVanishes n := by
  refine homologyVanishes_of_seen F (dgPoint z) fun p => ?_
  let ez := ((resolvedPiZeroIso k).app z.alg).symm ≪≫ eqToIso (pointRing_dgPoint z).symm
  obtain ⟨g, w, f, hg, hloc, hw⟩ := h (PrimeSpectrum.comap ez.hom.hom.toRingHom p)
  let := f.alg.hom.toRingHom.toAlgebra
  refine ⟨dgPoint w, (nerve.edgeMk f).map (toDgPoints X), isFlat_edgeMk f
    (IsLocalization.flat w.alg (Submonoid.powers g)), ?_, hw⟩
  let ew := ((resolvedPiZeroIso k).app w.alg).symm ≪≫ eqToIso (pointRing_dgPoint w).symm
  have hsq : pointMap (animatedAlgebras.piZero k) X.deRham.proj
      (((nerve.edgeMk f).map (toDgPoints X)).map (dgPoints.point X.deRham)) =
        ez.inv ≫ f.alg ≫ ew.hom := by
    refine (pointMap_dgPoint f).trans ?_
    have hn : (resolvedSemifree k ⋙ RanContractible.semifreePiZero k).map f.alg =
        (resolvedPiZeroIso k).hom.app z.alg ≫ f.alg ≫ (resolvedPiZeroIso k).inv.app w.alg := by
      rw [← Functor.id_map f.alg, ← NatTrans.naturality_assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    simp only [ez, ew, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, eqToIso.inv,
      eqToIso.hom, Iso.app_hom, Iso.app_inv, hn, Category.assoc]
  obtain ⟨q, hq⟩ : PrimeSpectrum.comap ez.hom.hom.toRingHom p ∈
      Set.range (PrimeSpectrum.comap f.alg.hom.toRingHom) := by
    rw [show Set.range (PrimeSpectrum.comap f.alg.hom.toRingHom) =
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum z.alg)) from
        PrimeSpectrum.localization_away_comap_range w.alg g]
    exact hg
  refine ⟨PrimeSpectrum.comap ew.inv.hom.toRingHom q, ?_⟩
  rw [hsq]
  refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
  change ew.inv.hom (ew.hom.hom (f.alg.hom (ez.inv.hom x))) ∈ q.asIdeal ↔ x ∈ p.asIdeal
  rw [show ew.inv.hom (ew.hom.hom (f.alg.hom (ez.inv.hom x))) = f.alg.hom (ez.inv.hom x) from
    ConcreteCategory.congr_hom ew.hom_inv_id _]
  have hq' := congrArg (fun r : PrimeSpectrum z.alg => ez.inv.hom x ∈ r.asIdeal) hq
  refine (iff_of_eq hq').trans ?_
  change ez.hom.hom (ez.inv.hom x) ∈ p.asIdeal ↔ _
  exact iff_of_eq (congrArg (· ∈ p.asIdeal) (ConcreteCategory.congr_hom ez.inv_hom_id x))

/-- **Lines are seen at localisations.** -/
theorem IsLineAt.of_localisations {z : CrystalPoint X}
    (h : ∀ p : PrimeSpectrum z.alg, ∃ (g : z.alg) (w : CrystalPoint X) (f : z ⟶ w),
      g ∉ p.asIdeal ∧ (letI := f.alg.hom.toRingHom.toAlgebra; IsLocalization.Away g w.alg) ∧
        IsLineAt F w) :
    IsLineAt F z := by
  have hv : ∀ a, ∀ n : ℤ, n ≠ 0 →
      ((valueTuple X.deRham F (dgPoint z)).obj a).toDGModule.HomologyVanishes n :=
    fun a n hn => homologyVanishes_of_localisations (fun p =>
      let ⟨g, w, f, hg, hloc, hw⟩ := h p
      ⟨g, w, f, hg, hloc, fun b => hw.homologyVanishes b n hn⟩) a
  refine ⟨hv, Module.Invertible.of_forall_exists_generator fun p => ?_⟩
  obtain ⟨g, w, f, hg, hloc, hw⟩ := h p
  have := hw.invertible
  exact (isSemilinearBaseChange_transition F f fun a n hn => hv a n hn.ne).exists_generator g
    p.asIdeal hg hloc

end LanglandsTheory.CrystalPoint

end
