/-
A left derived functor of finite homological amplitude that is an equivalence.
-/
import Canon.Lemmas.FloerLinks.Webster.AdjointEquivalence
import Canon.Lemmas.FloerLinks.Webster.TriangleIso
import Canon.Lemmas.FloerLinks.Webster.TotalUnit
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# A derived tensor product that is an equivalence

Let `F` be a functor of the modules of two blocks with a finite resolution `Ψ` by functors with
right adjoints `Φ` that are exact, as `- ⊗ B` has when `B` has a finite resolution by bimodules
projective over the second algebra. If on projective modules `Ψ` resolves `F` and
`M ⟶ Φ (F M)` is a quasi-isomorphism, and the totalisation of `Φ` detects quasi-isomorphisms,
then a left derived functor of `F` on `C↑` is an equivalence; its inverse is the totalisation of
`Φ`, which is so the right adjoint. This is Rickard's criterion in the form used for Webster's
crossing functors.

## Main results

* `FloerLinks.Webster.scaledComplexes_finTot`: totalisations keep `C↑`.
* `FloerLinks.Webster.isEquivalence_of_finite_resolution`: the criterion.
-/

universe u v

open CategoryTheory Limits ComplexShape HomologicalComplex₂

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

/-- Forgetting the gradings reflects isomorphisms. -/
theorem reflectsIsomorphisms_forget :
    (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls
      ν).ReflectsIsomorphisms := by
  infer_instance

/-- The totalisation of a finite complex of functors with bounded degrees keeps `C↑`. -/
theorem scaledComplexes_finTot (Ψ : Mod C Q D ls ν ⥤ CochainComplex (Mod C Q D ls' ν') ℤ)
    [Ψ.Additive] [HasTotals Ψ]
    (s : Finset ℤ) (hs : ∀ (M : Mod C Q D ls ν) (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q))
    (hb : ∀ q, IsDegreeBounded C Q D (Ψ ⋙ HomologicalComplex.eval _ (up ℤ) q))
    {X : CochainComplex (Mod C Q D ls ν) ℤ} (hX : scaledComplexes C Q D ls ν X) :
    scaledComplexes C Q D ls' ν' ((finTot Ψ).obj X) := by
  classical
  choose r hr using hb
  obtain ⟨M, N, hX⟩ := hX
  refine ⟨M - ∑ q ∈ s, (|D * q| + |r q|), N + ∑ q ∈ s, |q|, fun n j h => ?_⟩
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  have hsum := sum_totalProjection_ιTotal ((Ψ.mapHomologicalComplex (up ℤ)).obj X)
    (n := n) (s := s.image (n - ·)) fun p hp => hs (X.X p) _ fun hq =>
      hp (Finset.mem_image.2 ⟨n - p, hq, sub_sub_cancel n p⟩)
  have hx' := congrArg (fun f : ((finTot Ψ).obj X).X n ⟶ ((finTot Ψ).obj X).X n => f.hom.1 x) hsum
  refine hx'.symm.trans ?_
  have hzero : ∀ p ∈ s.image (n - ·),
      (totalProjection ((Ψ.mapHomologicalComplex (up ℤ)).obj X) n p).hom.1 x = 0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have h1 := Finset.single_le_sum (f := fun q : ℤ => |q|) (fun i _ => abs_nonneg i) hq
    have h2 := Finset.single_le_sum (f := fun q : ℤ => |D * q| + |r q|)
      (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hq
    have h3 : ((Ψ.obj (X.X (n - q))).X (n - (n - q))).obj.deg j = ⊥ := by
      refine hr (n - (n - q)) (X.X (n - q)) j fun i hi => hX _ i ?_
      rw [show n - (n - q) = q by omega] at hi
      refine h.imp (fun h => ?_) (fun h => ?_)
      · have := le_abs_self q
        omega
      · rw [mul_sub]
        have := neg_abs_le (r q)
        have := le_abs_self (r q)
        have := neg_abs_le ((D : ℤ) * q)
        omega
    have h4 := (totalProjection ((Ψ.mapHomologicalComplex (up ℤ)).obj X) n (n - q)).hom.2 j x hx
    exact (AddSubgroup.eq_bot_iff_forall _).1 h3 _ h4
  refine (map_sum (AddMonoidHom.mk' (fun f : ((finTot Ψ).obj X).X n ⟶ ((finTot Ψ).obj X).X n =>
    f.hom.1 x) fun _ _ => rfl) _ _).trans (Finset.sum_eq_zero fun p hp => ?_)
  show (ιTotal ((Ψ.mapHomologicalComplex (up ℤ)).obj X) (up ℤ) p (n - p) n
    (add_sub_cancel p n)).hom.1
      ((totalProjection ((Ψ.mapHomologicalComplex (up ℤ)).obj X) n p).hom.1 x) = 0
  rw [hzero p hp, map_zero]

/-- The terms of the cylinder of a complex of projectives are projective. -/
theorem projective_cylinder_X {A : Type*} [Category A] [Abelian A] (K : CochainComplex A ℤ)
    (h : ∀ i, Projective (K.X i)) (i : ℤ) : Projective (K.cylinder.X i) := by
  have h' : Projective ((K ⊞ K).X i) :=
    Projective.of_iso ((HomologicalComplex.eval A (up ℤ) i).mapBiprod K K).symm
      (haveI := h i; (inferInstanceAs (Projective (K.X i ⊞ K.X i))))
  exact Retract.projective (Y := K.X (i + 1) ⊞ (K ⊞ K).X i)
    { i := biprod.lift ((CochainComplex.mappingCone.fst _).1.v i (i + 1) rfl)
        ((CochainComplex.mappingCone.snd _).v i i (add_zero i))
      r := biprod.desc ((CochainComplex.mappingCone.inl _).v (i + 1) i (by omega))
        ((CochainComplex.mappingCone.inr _).f i)
      retract := biprod.lift_desc.trans
        (CochainComplex.mappingCone.id_X (biprod.lift (𝟙 K) (-𝟙 K)) i (i + 1) rfl) }

section Criterion

variable {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
  {Ψ : Mod C Q D ls ν ⥤ CochainComplex (Mod C Q D ls' ν') ℤ} [Ψ.Additive]
  {Φ : Mod C Q D ls' ν' ⥤ CochainComplex (Mod C Q D ls ν) ℤ} [Φ.Additive]
  [HasTotals Ψ] [HasTotals Φ]
  (ε : Ψ ⟶ F ⋙ HomologicalComplex.single _ (up ℤ) 0) (s : Finset ℤ)
  (e : ∀ (p : ℤ) (M : Mod C Q D ls ν) (N : Mod C Q D ls' ν'),
    ((Ψ.obj M).X p ⟶ N) ≃+ (M ⟶ (Φ.obj N).X (-p)))
  (hleft : ∀ (p : ℤ) {M M' : Mod C Q D ls ν} (N : Mod C Q D ls' ν') (a : M ⟶ M')
    (g : (Ψ.obj M').X p ⟶ N), e p M N ((Ψ.map a).f p ≫ g) = a ≫ e p M' N g)
  (hright : ∀ (p : ℤ) (M : Mod C Q D ls ν) {N N' : Mod C Q D ls' ν'}
    (g : (Ψ.obj M).X p ⟶ N) (b : N ⟶ N'),
    e p M N' (g ≫ b) = e p M N g ≫ (Φ.map b).f (-p))
  (hd : ∀ (p : ℤ) (M : Mod C Q D ls ν) (N : Mod C Q D ls' ν')
    (g : (Ψ.obj M).X (p + 1) ⟶ N),
    e p M N ((Ψ.obj M).d p (p + 1) ≫ g) =
      p.negOnePow • (e (p + 1) M N g ≫ (Φ.obj N).d (-(p + 1)) (-p)))

include hleft hright hd in
/-- **Rickard's criterion on `C↑`**: if `F` has a finite resolution `Ψ` by functors of bounded
degree whose right adjoints `Φ` are exact and of bounded degree, `Ψ` resolves `F` and the
transposed augmentation is a quasi-isomorphism on projective modules, and the totalisation of `Φ`
detects quasi-isomorphisms, then every left derived functor of `F` is an equivalence. -/
theorem isEquivalence_of_finite_resolution (hres : HasUpperResolutions C Q D ls ν)
    (hs : (0 : ℤ) ∈ s) (hΨ : ∀ (M : Mod C Q D ls ν) (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q))
    (hΦ : ∀ (N : Mod C Q D ls' ν') (p : ℤ), p ∉ s → IsZero ((Φ.obj N).X (-p)))
    (hΨb : ∀ q, IsDegreeBounded C Q D (Ψ ⋙ HomologicalComplex.eval _ (up ℤ) q))
    (hΦb : ∀ q, IsDegreeBounded C Q D (Φ ⋙ HomologicalComplex.eval _ (up ℤ) q))
    [∀ q, (Φ ⋙ HomologicalComplex.eval _ (up ℤ) q).PreservesHomology]
    (hε : ∀ M : Mod C Q D ls ν, Projective M → QuasiIso (ε.app M))
    (hσ : ∀ M : Mod C Q D ls ν, Projective M →
      QuasiIso ((transposedAugmentation ε e hleft hright hd).app M))
    (hdetect : TotalReflectsQuasiIso Φ)
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsLeftDerived F hF K) : K.IsEquivalence := by
  classical
  let Q₁ := (scaledQuasiIso C Q D ls ν).Q
  let Q₂ := (scaledQuasiIso C Q D ls' ν').Q
  let G := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν
  let G' := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls' ν'
  have := preservesHomology_forget C Q D ls ν
  have := preservesHomology_forget C Q D ls' ν'
  have hΦ' : ∀ (N : Mod C Q D ls' ν') (q : ℤ), q ∉ s.image (- ·) → IsZero ((Φ.obj N).X q) :=
    fun N q hq => neg_neg q ▸ hΦ N (-q) fun h => hq (Finset.mem_image.2 ⟨-q, h, neg_neg q⟩)
  let L : Cplx C Q D ls ν ⥤ Cplx C Q D ls' ν' :=
    ObjectProperty.lift _ ((scaledComplexes C Q D ls ν).ι ⋙ finTot Ψ) fun X =>
      scaledComplexes_finTot Ψ s hΨ hΨb X.property
  let R : Cplx C Q D ls' ν' ⥤ Cplx C Q D ls ν :=
    ObjectProperty.lift _ ((scaledComplexes C Q D ls' ν').ι ⋙ finTot Φ) fun Y =>
      scaledComplexes_finTot Φ _ hΦ' hΦb Y.property
  obtain ⟨adj₀, aug, haug, hunit⟩ :=
    exists_adjunction_augmentation ε s e hleft hright hd hΦ G' G hs hΨ
  let adj : L ⊣ R := adj₀.restrictFullyFaithful (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)
  let τ : L ⟶ termwise F hF :=
    { app := fun X => ObjectProperty.homMk (aug.app X.obj)
      naturality := fun X Y f => ObjectProperty.hom_ext _ (aug.naturality f.hom) }
  have hbound : ∀ X : Cplx C Q D ls ν, ∃ b, ∀ i, b < i → IsZero (X.obj.X i) := fun X => by
    obtain ⟨M, N, hX⟩ := X.property
    exact ⟨N, fun i hi => isZero_of_deg_eq_bot C Q D ls ν _ fun j => hX i j (Or.inl hi.le)⟩
  have hτ : ∀ X, IsProjectiveCplx X → QuasiIso (aug.app X.obj) := fun X hX => by
    obtain ⟨b, hb⟩ := hbound X
    exact haug X.obj b hb fun i => hε _ (hX i)
  have hR : ∀ {Y Y' : CochainComplex (Mod C Q D ls' ν') ℤ} (g : Y ⟶ Y'), QuasiIso g →
      QuasiIso ((finTot Φ).map g) := fun g hg => quasiIso_finTot_map G _ hΦ' g
  have hRinv : (scaledQuasiIso C Q D ls' ν').IsInvertedBy (R ⋙ Q₁) := fun Y Y' g hg =>
    Localization.inverts Q₁ _ _ ((scaledQuasiIso_iff C Q D ls ν (R.map g)).2
      (hR g.hom ((scaledQuasiIso_iff C Q D ls' ν' g).1 hg)))
  have hiso : ∀ {X Y : Cplx C Q D ls' ν'} (f : X ⟶ Y), QuasiIso f.hom → IsIso (Q₂.map f) :=
    fun f hf => Localization.inverts Q₂ _ _ ((scaledQuasiIso_iff C Q D ls' ν' f).2 hf)
  obtain ⟨α, hα⟩ := hK
  refine (isEquivalence_of_adjoint_resolutions (Q₁ := Q₁) (Q₂ := Q₂)
    (P := fun X => IsProjectiveCplx X) adj (scaledQuasiIso C Q D ls ν) (scaledQuasiIso C Q D ls' ν')
    (R' := Localization.lift (R ⋙ Q₁) hRinv Q₂) (Localization.fac _ hRinv Q₂)
    (fun X => ?_) (fun X X' hX _ h => exists_map_eq_of_isProjectiveCplx hX h) ?_ α
    (fun X hX => isIso_counit_app hres α X hX) τ (fun X hX => hiso _ (hτ X hX)) ?_ ?_).1
  · obtain ⟨X', p, hX', hp⟩ := exists_resolution_cplx C Q D ls ν hres X
    exact ⟨X', p, hX', Localization.inverts Q₁ _ _ ((scaledQuasiIso_iff C Q D ls ν p).2 hp)⟩
  · -- `L` does not see homotopies out of complexes of projectives
    intro X Y hX f g h
    obtain ⟨H⟩ := homotopy_of_Q_map_eq hX f g h
    let B : Cplx C Q D ls ν := ⟨X.obj ⊞ X.obj, scaledComplexes_biprod C Q D ls ν X X⟩
    let Z : Cplx C Q D ls ν := ⟨X.obj.cylinder, scaledComplexes_mappingCone C Q D
      (ObjectProperty.homMk (biprod.lift (𝟙 X.obj) (-𝟙 X.obj)) : X ⟶ B)⟩
    let π : Z ⟶ X := ObjectProperty.homMk (HomologicalComplex.cylinder.π X.obj)
    let a : X ⟶ Z := ObjectProperty.homMk (HomologicalComplex.cylinder.ι₀ X.obj)
    let b : X ⟶ Z := ObjectProperty.homMk (HomologicalComplex.cylinder.ι₁ X.obj)
    let d : Z ⟶ Y := ObjectProperty.homMk (HomologicalComplex.cylinder.desc f.hom g.hom H)
    have hZ : IsProjectiveCplx Z := projective_cylinder_X X.obj hX
    have hT : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map π.hom) :=
      homotopyEquivalences_le_quasiIso _ _ _ ⟨F.mapHomotopyEquiv
        (HomologicalComplex.cylinder.homotopyEquiv X.obj fun j => ⟨j - 1, by simp⟩), rfl⟩
    have hπ : IsIso (Q₂.map (L.map π)) := by
      refine hiso _ ?_
      show QuasiIso ((finTot Ψ).map π.hom)
      have := hτ X hX
      have := hτ Z hZ
      have : QuasiIso (((finTot Ψ).map π.hom) ≫ aug.app X.obj) := by
        rw [aug.naturality]
        infer_instance
      exact quasiIso_of_comp_right _ (aug.app X.obj)
    have hab : Q₂.map (L.map a) = Q₂.map (L.map b) := by
      rw [← cancel_mono (Q₂.map (L.map π)), ← Q₂.map_comp, ← Q₂.map_comp, ← L.map_comp,
        ← L.map_comp]
      exact congrArg (fun x => Q₂.map (L.map x)) (ObjectProperty.hom_ext _ (by simp [a, b, π]))
    rw [show f = a ≫ d from ObjectProperty.hom_ext _ (by simp [a, d]),
      show g = b ≫ d from ObjectProperty.hom_ext _ (by simp [b, d]), L.map_comp, L.map_comp,
      Q₂.map_comp, Q₂.map_comp, hab]
  · intro X hX
    refine Localization.inverts Q₁ _ _ ((scaledQuasiIso_iff C Q D ls ν _).2 ?_)
    obtain ⟨b, hb⟩ := hbound X
    have h1 : QuasiIso (adj₀.unit.app X.obj) :=
      hunit X.obj b hb (fun i => hσ _ (hX i)) (hR _ (hτ X hX))
    have h2 : (scaledComplexes C Q D ls ν).ι.map (adj.unit.app X) = adj₀.unit.app X.obj := by
      refine (Adjunction.map_restrictFullyFaithful_unit_app adj₀ _ _ _ _ X).trans ?_
      simp
    show QuasiIso ((scaledComplexes C Q D ls ν).ι.map (adj.unit.app X))
    rw [h2]
    exact h1
  · intro Y Y' g hg
    exact hiso g (hdetect g.hom (quasiIso_of_isIso_Q_map (R.map g)))

end Criterion

end FloerLinks.Webster
