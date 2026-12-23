import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CurveAtlas

/-!
# An affine étale cover of the powers of a smooth curve

Let `p` be an étale map from an affine scheme to a separated scheme `X`.  Its fibre product with a
tuple of points of `X` over an algebra is affine and étale over the algebra.  For the étale
coordinate of an affine cover of a smooth curve it is the power of the cover, with étale
coordinates, and for the cover itself it is the fibre product of this power.

## Main results

* `LanglandsStatement.exists_tuplePullback`: fibre products with tuples of points;
* `LanglandsStatement.exists_powerCover`: the cover of a power of the curve.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace LanglandsStatement

variable {k : Type u}

/-- **Fibre products of an étale map with tuples of points** are affine and étale. -/
theorem exists_tuplePullback [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    {A B : CommAlgCat.{u} k} (p : testScheme A ⟶ X) [Etale p.left] :
    ∀ {m : ℕ} (q : Fin m → (testScheme B ⟶ X)),
      ∃ (C : CommAlgCat.{u} k) (a : Fin m → (A ⟶ C)) (b : B ⟶ C),
        (∀ i, testHom (a i) ≫ p = testHom b ≫ q i) ∧ b.hom.toRingHom.Etale ∧
        (Surjective p.left → Function.Surjective (PrimeSpectrum.comap b.hom.toRingHom)) ∧
        ∀ {D : CommAlgCat.{u} k} (f : Fin m → (A ⟶ D)) (g : B ⟶ D),
          (∀ i, testHom (f i) ≫ p = testHom g ≫ q i) →
            ∃! t : C ⟶ D, (∀ i, a i ≫ t = f i) ∧ b ≫ t = g
  | 0, _ => ⟨B, Fin.elim0, 𝟙 B, fun i => i.elim0, RingHom.Etale.containsIdentities _,
      fun _ => Function.surjective_id, fun _ g _ => ⟨g, ⟨fun i => i.elim0, Category.id_comp g⟩,
        fun t ht => (Category.id_comp t).symm.trans ht.2⟩⟩
  | m + 1, q => by
    obtain ⟨C₀, a₀, b₀, h₀, he₀, hs₀, hu₀⟩ := exists_tuplePullback p fun i => q i.succ
    obtain ⟨C, a, b, h⟩ := exists_isPullback_testHom p (testHom b₀ ≫ q 0)
    have hC {R S T : CommAlgCat.{u} k} (x : R ⟶ S) (y : S ⟶ T) :
        testHom (x ≫ y) = testHom y ≫ testHom x := PuncturedDiscData.testHom_comp _ _
    refine ⟨C, Fin.cons a fun i => a₀ i ≫ b, b₀ ≫ b, fun i => ?_,
      RingHom.Etale.stableUnderComposition _ _ he₀ (etale_of_isPullback_testHom h), fun hp r => ?_,
      fun f g hfg => ?_⟩
    · cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, hC, Category.assoc]
        exact h.w
      | succ i => rw [Fin.cons_succ, hC, hC, Category.assoc, Category.assoc, h₀]
    · obtain ⟨s, rfl⟩ := hs₀ hp r
      obtain ⟨t, rfl⟩ := surjective_comap_of_isPullback_testHom h s
      exact ⟨t, rfl⟩
    · obtain ⟨t₀, ⟨ha₀, hb₀⟩, ht₀⟩ := hu₀ (fun i => f i.succ) g fun i => hfg i.succ
      obtain ⟨t, ⟨ha, hb⟩, ht⟩ := existsUnique_of_isPullback_testHom h (f 0) t₀ (by
        rw [hfg, ← hb₀, hC, Category.assoc])
      exact ⟨t, ⟨Fin.cases ha fun i => (Category.assoc _ _ _).trans (hb ▸ ha₀ i),
        (Category.assoc _ _ _).trans (hb ▸ hb₀)⟩, fun t' ht' => ht t' ⟨ht'.1 0, ht₀ _
          ⟨fun i => (Category.assoc _ _ _).symm.trans (ht'.1 i.succ),
            (Category.assoc _ _ _).symm.trans ht'.2⟩⟩⟩

/-- **An affine étale cover of the powers of a smooth curve**, with étale coordinates: a tuple of
points over an algebra, and its fibre products with all tuples of points. -/
theorem exists_powerCover [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (m : ℕ) :
    ∃ (B : CommAlgCat.{u} k) (p : Fin m → (testScheme B ⟶ X)) (f : MvPolynomial (Fin m) k →ₐ[k] B),
      f.Etale ∧ ∀ {A : CommAlgCat.{u} k} (q : Fin m → (testScheme A ⟶ X)),
        ∃ (C : CommAlgCat.{u} k) (a : B ⟶ C) (b : A ⟶ C),
          (∀ i, testHom a ≫ p i = testHom b ≫ q i) ∧ b.hom.toRingHom.Etale ∧
          Function.Surjective (PrimeSpectrum.comap b.hom.toRingHom) ∧
          ∀ {D : CommAlgCat.{u} k} (f : B ⟶ D) (g : A ⟶ D),
            (∀ i, testHom f ≫ p i = testHom g ≫ q i) → ∃! t : C ⟶ D, a ≫ t = f ∧ b ≫ t = g := by
  obtain ⟨B₁, p₁, f₁, hf₁, _, hs⟩ := exists_affineEtaleCover X
  have : Etale (testHom (CommAlgCat.ofHom f₁)).left :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 hf₁
  obtain ⟨B, j, f, hjf, hf, -, hu⟩ := exists_tuplePullback (testHom (CommAlgCat.ofHom f₁))
    fun i : Fin m => testHom (CommAlgCat.ofHom (MvPolynomial.rename (R := k) fun _ : Fin 1 => i))
  have hX (i l) : f.hom (.X i) = (j i).hom (f₁ (.X l)) := by
    have h := hjf i
    rw [← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp] at h
    have h := Quiver.Hom.op_inj (algSpec.fullyFaithful.map_injective h)
    simpa using (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) (.X l)).symm
  have hB {D : CommAlgCat.{u} k} (g : Fin m → (B₁ ⟶ D)) : ∃! t : B ⟶ D, ∀ i, j i ≫ t = g i := by
    obtain ⟨t, ht, hu⟩ := hu g
      (CommAlgCat.ofHom (MvPolynomial.aeval fun i => (g i).hom (f₁ (.X 0)))) fun i => by
        rw [← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp]
        refine congrArg testHom (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun l => ?_))
        obtain rfl := Subsingleton.elim l 0
        simp
    refine ⟨t, ht.1, fun t' ht' => hu t' ⟨ht', CommAlgCat.hom_ext (MvPolynomial.algHom_ext
      fun i => ?_)⟩⟩
    simp [hX i 0, ← ht']
  refine ⟨B, fun i => testHom (j i) ≫ p₁, f.hom, hf, fun q => ?_⟩
  obtain ⟨C, a₁, b, hab, hb, hs', hC⟩ := exists_tuplePullback p₁ q
  obtain ⟨a, ha, -⟩ := hB a₁
  refine ⟨C, a, b, fun i => ?_, hb, hs' hs, fun f g hfg => ?_⟩
  · rw [← hab, ← ha, PuncturedDiscData.testHom_comp, Category.assoc]
  · obtain ⟨t, ht, hu⟩ := hC (fun i => j i ≫ f) g fun i => by
      rw [← hfg, PuncturedDiscData.testHom_comp, Category.assoc]
    refine ⟨t, ⟨(hB fun i => j i ≫ f).unique (fun i => ?_) fun i => rfl, ht.2⟩, fun t' ht' =>
      hu t' ⟨fun i => ?_, ht'.2⟩⟩
    · rw [← Category.assoc, ha, ht.1]
    · rw [← ha, Category.assoc, ht'.1]

end LanglandsStatement

end
