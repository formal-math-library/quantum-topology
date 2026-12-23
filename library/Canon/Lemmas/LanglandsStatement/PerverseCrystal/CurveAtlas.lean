import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.LanglandsSpectral.SL.CurveCharts

/-!
# An affine étale cover of a smooth curve

A quasi-compact smooth curve has a surjective étale map from an affine scheme with an étale
coordinate, the disjoint union of affine charts.  Over a separated scheme the fibre products of
affine schemes are affine, so they are coproducts of algebras.

## Main results

* `LanglandsStatement.exists_isPullback_testHom`: fibre products of affine schemes;
* `LanglandsStatement.existsUnique_of_isPullback_testHom`: maps of algebras out of them;
* `LanglandsStatement.exists_affineEtaleCover`: the cover.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

noncomputable section

namespace LanglandsStatement

variable {k : Type u}

section FibreProduct

variable [CommRing k] {X : Over (Spec (CommRingCat.of k))} {A B C : CommAlgCat.{u} k}
  {p : testScheme A ⟶ X} {q : testScheme B ⟶ X} {a : A ⟶ C} {b : B ⟶ C}

/-- **Over a separated scheme fibre products of affine schemes are affine.** -/
theorem exists_isPullback_testHom [IsSeparated X.hom] (p : testScheme A ⟶ X)
    (q : testScheme B ⟶ X) : ∃ (C : CommAlgCat.{u} k) (a : A ⟶ C) (b : B ⟶ C),
      IsPullback (testHom a) (testHom b) p q := by
  have : IsAffineHom p.left := by
    have : IsAffineHom (p.left ≫ X.hom) := by
      rw [Over.w p]
      exact inferInstanceAs (IsAffineHom (Spec.map _))
    exact .of_comp p.left X.hom
  have : IsAffineHom (pullback.snd p q).left :=
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback p q).map (Over.forget _)) ‹_›
  obtain ⟨⟨C⟩, ⟨e⟩⟩ := essImage_algSpec.2 (isAffine_of_isAffineHom (pullback.snd p q).left)
  obtain ⟨a, ha⟩ := algSpec.fullyFaithful.map_surjective (e.hom ≫ pullback.fst p q)
  obtain ⟨b, hb⟩ := algSpec.fullyFaithful.map_surjective (e.hom ≫ pullback.snd p q)
  exact ⟨C, a.unop, b.unop, (IsPullback.of_hasPullback p q).of_iso e.symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ((Category.comp_id _).trans (e.eq_inv_comp.2 ha.symm))
    ((Category.comp_id _).trans (e.eq_inv_comp.2 hb.symm)) (by simp) (by simp)⟩

variable (h : IsPullback (testHom a) (testHom b) p q)

include h

/-- **Maps of algebras out of a fibre product.** -/
theorem existsUnique_of_isPullback_testHom {D : CommAlgCat.{u} k} (f : A ⟶ D) (g : B ⟶ D)
    (hfg : testHom f ≫ p = testHom g ≫ q) : ∃! t : C ⟶ D, a ≫ t = f ∧ b ≫ t = g := by
  obtain ⟨t, ht⟩ := algSpec.fullyFaithful.map_surjective (h.lift _ _ hfg)
  have hF {R S : CommAlgCat.{u} k} {x y : R ⟶ S} (hxy : testHom x = testHom y) : x = y :=
    Quiver.Hom.op_inj (algSpec.fullyFaithful.map_injective hxy)
  have hC {R S T : CommAlgCat.{u} k} (x : R ⟶ S) (y : S ⟶ T) :
      testHom (x ≫ y) = testHom y ≫ testHom x := (algSpec _).map_comp _ _
  refine ⟨t.unop, ⟨hF ?_, hF ?_⟩, fun t' ht' => hF (h.hom_ext ?_ ?_)⟩
  · exact (hC _ _).trans ((congrArg (· ≫ testHom a) ht).trans (h.lift_fst _ _ _))
  · exact (hC _ _).trans ((congrArg (· ≫ testHom b) ht).trans (h.lift_snd _ _ _))
  · exact (hC _ _).symm.trans ((congrArg testHom ht'.1).trans
      ((congrArg (· ≫ testHom a) ht).trans (h.lift_fst _ _ _)).symm)
  · exact (hC _ _).symm.trans ((congrArg testHom ht'.2).trans
      ((congrArg (· ≫ testHom b) ht).trans (h.lift_snd _ _ _)).symm)

/-- The projection of a fibre product is étale. -/
theorem etale_of_isPullback_testHom [Etale p.left] : b.hom.toRingHom.Etale :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).1
    (MorphismProperty.of_isPullback (h.map (Over.forget _)) ‹Etale p.left›)

/-- The projection of a fibre product is surjective on spectra. -/
theorem surjective_comap_of_isPullback_testHom [Surjective p.left] :
    Function.Surjective (PrimeSpectrum.comap b.hom.toRingHom) :=
  (MorphismProperty.of_isPullback (P := @Surjective) (h.map (Over.forget _)) ‹_›).surj

end FibreProduct

/-- **The affine étale cover of a smooth curve.** -/
theorem exists_affineEtaleCover [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom] :
    ∃ (B : CommAlgCat.{u} k) (p : testScheme B ⟶ X) (f : MvPolynomial (Fin 1) k →ₐ[k] B),
      f.Etale ∧ Etale p.left ∧ Surjective p.left := by
  choose V hV hx g hg hge using fun x : X.left =>
    LanglandsSpectral.exists_etaleCoordinate (X := X) x
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.left))
    (fun x => (V x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩
  let _ (i : s) : Algebra k Γ(X.left, V i) := (LanglandsSpectral.constantsMap (V i)).toAlgebra
  let _ (i : s) : Algebra (MvPolynomial (Fin 1) k) Γ(X.left, V i) := (g i).toAlgebra
  have (i : s) : Algebra.Etale (MvPolynomial (Fin 1) k) Γ(X.left, V i) := hge i
  let σ := sigmaSpec fun i : s => Γ(X.left, V i)
  let π := inv σ ≫ Sigma.desc fun i : s => (hV i).fromSpec
  have hι (i : s) : (hV i).fromSpec ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, V i))) := by
    change _ = Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ (V i) _)
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) (hV i) _).symm
  have hπ : π ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k (∀ i : s, Γ(X.left, V i)))) := by
    rw [Category.assoc, IsIso.inv_comp_eq]
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_desc_assoc, hι, ι_sigmaSpec_assoc]
    exact Spec.map_comp (CommRingCat.ofHom (algebraMap k (∀ i : s, Γ(X.left, V i))))
      (CommRingCat.ofHom (Pi.evalRingHom (fun i : s => Γ(X.left, V i)) i))
  refine ⟨.of k (∀ i : s, Γ(X.left, V i)), Over.homMk π hπ, AlgHom.pi fun i =>
    { g i with commutes' := RingHom.congr_fun (hg i) }, ?_, ?_, ?_⟩
  · exact RingHom.etale_algebraMap.2
      (inferInstance : Algebra.Etale (MvPolynomial (Fin 1) k) (∀ i : s, Γ(X.left, V i)))
  · have : IsZariskiLocalAtSource @Etale.{u} :=
      @HasRingHomProperty.instIsZariskiLocalAtSource @Etale.{u} RingHom.Etale inferInstance
    have : Etale (Sigma.desc fun i : s => (hV i).fromSpec) :=
      IsZariskiLocalAtSource.sigmaDesc fun i => inferInstance
    exact inferInstanceAs (Etale (inv σ ≫ _))
  · have : Surjective (Sigma.desc fun i : s => (hV i).fromSpec) :=
      Surjective.sigmaDesc_of_union_range_eq_univ (Set.eq_univ_of_forall fun x => by
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
        exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, (hV i).range_fromSpec ▸ hxi⟩)
    exact inferInstanceAs (Surjective (inv σ ≫ _))

end LanglandsStatement
