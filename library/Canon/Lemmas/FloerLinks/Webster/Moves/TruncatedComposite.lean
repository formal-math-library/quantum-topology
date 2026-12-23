/-
A composite of two derived functors with the homology of the second in one degree.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.RowComparison
import Canon.Lemmas.FloerLinks.Webster.TiltingEquivalence

/-!
# A composite of derived functors concentrated in one degree

Let `G`, `F` and `E` be functors between the modules of blocks, and `Ψ` a finite complex of
functors that resolves `F` on projective modules and keeps the quasi-isomorphisms from projective
complexes to values of `G`. If on projective modules the complex `Ψ (G M)` has the shifted `E M`
as its only cohomology, in one degree and naturally in `M`, then the composite of the left derived
functors of `G` and `F` is that of `E` followed by the shift. So crossed cups are reversed cups
and, with `E` the identity, zigzags are straight: the derived tensor product of their bimodules
lives in one homological degree, and a resolution cut off at that degree is finite.

## Main results

* `FloerLinks.Webster.finTot_Q_map_eq`: totalisations of resolutions do not see homotopies out
  of complexes of projectives.
* `FloerLinks.Webster.nonempty_iso_shift_of_truncated_resolution`: the composite is a derived
  functor followed by a shift.
-/

universe u v

open CategoryTheory Limits ComplexShape HomologicalComplex₂

noncomputable section

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

/-- A complex of `C↑` is bounded above. -/
theorem exists_forall_isZero_X (X : Cplx C Q D ls ν) : ∃ b, ∀ i, b < i → IsZero (X.obj.X i) := by
  obtain ⟨M, N, hX⟩ := X.property
  exact ⟨N, fun i hi => isZero_of_deg_eq_bot C Q D ls ν _ fun j => hX i j (Or.inl hi.le)⟩

section Totalisation

variable {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive]
  {Ψ : Mod C Q D ls ν ⥤ CochainComplex (Mod C Q D ls' ν') ℤ} [Ψ.Additive] [HasTotals Ψ]
  (ε : Ψ ⟶ F ⋙ HomologicalComplex.single _ (up ℤ) 0) (s : Finset ℤ)

/-- On complexes of projectives, the totalisation of a finite resolution of `F` computes `F`. -/
theorem quasiIso_augmentation_cplx (hs : (0 : ℤ) ∈ s)
    (hΨ : ∀ (M : Mod C Q D ls ν) (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q))
    (hε : ∀ M : Mod C Q D ls ν, Projective M → QuasiIso (ε.app M))
    (X : Cplx C Q D ls ν) (hX : IsProjectiveCplx X) : QuasiIso ((augmentation ε).app X.obj) := by
  obtain ⟨b, hb⟩ := exists_forall_isZero_X X
  have := preservesHomology_forget C Q D ls' ν'
  exact quasiIso_augmentation_app ε
    (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls' ν') s hs hΨ X.obj b hb
    fun i => hε _ (hX i)

include ε in
/-- The totalisation of a finite resolution does not see homotopies out of complexes of
projectives. -/
theorem finTot_Q_map_eq (hs : (0 : ℤ) ∈ s)
    (hΨ : ∀ (M : Mod C Q D ls ν) (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q))
    (hΨb : ∀ q, IsDegreeBounded C Q D (Ψ ⋙ HomologicalComplex.eval _ (up ℤ) q))
    (hε : ∀ M : Mod C Q D ls ν, Projective M → QuasiIso (ε.app M))
    (L : Cplx C Q D ls ν ⥤ Cplx C Q D ls' ν')
    (hL : L = ObjectProperty.lift _ ((scaledComplexes C Q D ls ν).ι ⋙ finTot Ψ) fun X =>
      scaledComplexes_finTot Ψ s hΨ hΨb X.property)
    {X Y : Cplx C Q D ls ν} (hX : IsProjectiveCplx X) (f g : X ⟶ Y)
    (h : (scaledQuasiIso C Q D ls ν).Q.map f = (scaledQuasiIso C Q D ls ν).Q.map g) :
    (scaledQuasiIso C Q D ls' ν').Q.map (L.map f) =
      (scaledQuasiIso C Q D ls' ν').Q.map (L.map g) := by
  subst hL
  let Q₂ := (scaledQuasiIso C Q D ls' ν').Q
  let L : Cplx C Q D ls ν ⥤ Cplx C Q D ls' ν' :=
    ObjectProperty.lift _ ((scaledComplexes C Q D ls ν).ι ⋙ finTot Ψ) fun X =>
      scaledComplexes_finTot Ψ s hΨ hΨb X.property
  obtain ⟨H⟩ := homotopy_of_Q_map_eq hX f g h
  let B : Cplx C Q D ls ν := ⟨X.obj ⊞ X.obj, scaledComplexes_biprod C Q D ls ν X X⟩
  let Z : Cplx C Q D ls ν := ⟨X.obj.cylinder, scaledComplexes_mappingCone C Q D
    (ObjectProperty.homMk (biprod.lift (𝟙 X.obj) (-𝟙 X.obj)) : X ⟶ B)⟩
  let π : Z ⟶ X := ObjectProperty.homMk (HomologicalComplex.cylinder.π X.obj)
  let a : X ⟶ Z := ObjectProperty.homMk (HomologicalComplex.cylinder.ι₀ X.obj)
  let b : X ⟶ Z := ObjectProperty.homMk (HomologicalComplex.cylinder.ι₁ X.obj)
  let d : Z ⟶ Y := ObjectProperty.homMk (HomologicalComplex.cylinder.desc f.hom g.hom H)
  have hT : QuasiIso ((F.mapHomologicalComplex (up ℤ)).map π.hom) :=
    homotopyEquivalences_le_quasiIso _ _ _ ⟨F.mapHomotopyEquiv
      (HomologicalComplex.cylinder.homotopyEquiv X.obj fun j => ⟨j - 1, by simp⟩), rfl⟩
  have hπ : IsIso (Q₂.map (L.map π)) := by
    refine Localization.inverts Q₂ _ _ ((scaledQuasiIso_iff C Q D ls' ν' _).2 ?_)
    show QuasiIso ((finTot Ψ).map π.hom)
    have := quasiIso_augmentation_cplx ε s hs hΨ hε X hX
    have := quasiIso_augmentation_cplx ε s hs hΨ hε Z (projective_cylinder_X X.obj hX)
    have : QuasiIso (((finTot Ψ).map π.hom) ≫ (augmentation ε).app X.obj) := by
      rw [(augmentation ε).naturality]
      infer_instance
    exact quasiIso_of_comp_right _ ((augmentation ε).app X.obj)
  have hab : Q₂.map (L.map a) = Q₂.map (L.map b) := by
    rw [← cancel_mono (Q₂.map (L.map π)), ← Q₂.map_comp, ← Q₂.map_comp, ← L.map_comp,
      ← L.map_comp]
    exact congrArg (fun x => Q₂.map (L.map x)) (ObjectProperty.hom_ext _ (by simp [a, b, π]))
  show Q₂.map (L.map f) = Q₂.map (L.map g)
  rw [show f = a ≫ d from ObjectProperty.hom_ext _ (by simp [a, d]),
    show g = b ≫ d from ObjectProperty.hom_ext _ (by simp [b, d]), L.map_comp, L.map_comp,
    Q₂.map_comp, Q₂.map_comp, hab]

end Totalisation

section Composite

variable {l'' : ℕ} {ls'' : Fin l'' → I → ℕ} {ν'' : Multiset I}
  {G : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [G.Additive] {hGb : IsDegreeBounded C Q D G}
  {F : Mod C Q D ls' ν' ⥤ Mod C Q D ls'' ν''} [F.Additive] {hFb : IsDegreeBounded C Q D F}
  {E : Mod C Q D ls ν ⥤ Mod C Q D ls'' ν''} [E.Additive] {hEb : IsDegreeBounded C Q D E}
  {Ψ : Mod C Q D ls' ν' ⥤ CochainComplex (Mod C Q D ls'' ν'') ℤ} [Ψ.Additive] [HasTotals Ψ]
  (ε : Ψ ⟶ F ⋙ HomologicalComplex.single _ (up ℤ) 0) (s : Finset ℤ) (a t : ℤ)
  (η : placedAt (E ⋙ gradingShift C Q D ls'' ν'' (-a)) t ⟶ G ⋙ Ψ)

include ε η in
/-- **A composite concentrated in one degree**: if the finite complex `Ψ` resolves `F` on
projective modules and keeps the quasi-isomorphisms from projective complexes to values of `G` at
projective modules, and `η` identifies the cohomology of `Ψ (G M)` with the shifted value `E M`
in the one degree `-t` for projective `M`, then the composite of left derived functors of `G` and `F`
is a left derived functor of `E` followed by the shift `(a)[t]`. -/
theorem nonempty_iso_shift_of_truncated_resolution (hres : HasUpperResolutions C Q D ls ν)
    (hres' : HasUpperResolutions C Q D ls' ν') (hs : (0 : ℤ) ∈ s)
    (hΨ : ∀ (M : Mod C Q D ls' ν') (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q))
    (hΨb : ∀ q, IsDegreeBounded C Q D (Ψ ⋙ HomologicalComplex.eval _ (up ℤ) q))
    (hε : ∀ M : Mod C Q D ls' ν', Projective M → QuasiIso (ε.app M))
    (hrow : ∀ (q : ℤ) (R : Cplx C Q D ls' ν') (X : Cplx C Q D ls ν)
      (π : R ⟶ (termwise G hGb).obj X), IsProjectiveCplx R → IsProjectiveCplx X →
      QuasiIso π.hom →
      QuasiIso (((Ψ ⋙ HomologicalComplex.eval _ (up ℤ) q).mapHomologicalComplex (up ℤ)).map
        π.hom))
    (hη : ∀ M : Mod C Q D ls ν, Projective M → QuasiIso (η.app M))
    {KG : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {KF : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    {KE : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    (hKG : IsLeftDerived G hGb KG) (hKF : IsLeftDerived F hFb KF)
    (hKE : IsLeftDerived E hEb KE) :
    Nonempty (KG ⋙ KF ≅ KE ⋙ shift C Q D ls'' ν'' a t) := by
  classical
  let W := scaledQuasiIso C Q D ls ν
  let W'' := scaledQuasiIso C Q D ls'' ν''
  let W' := scaledQuasiIso C Q D ls' ν'
  let forget := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls'' ν''
  have := preservesHomology_forget C Q D ls'' ν''
  let L : Cplx C Q D ls' ν' ⥤ Cplx C Q D ls'' ν'' :=
    ObjectProperty.lift _ ((scaledComplexes C Q D ls' ν').ι ⋙ finTot Ψ) fun X =>
      scaledComplexes_finTot Ψ s hΨ hΨb X.property
  let τ : L ⟶ termwise F hFb :=
    { app := fun X => ObjectProperty.homMk ((augmentation ε).app X.obj)
      naturality := fun X Y f => ObjectProperty.hom_ext _ ((augmentation ε).naturality f.hom) }
  obtain ⟨α, hα⟩ := hKG
  obtain ⟨β, hβ⟩ := hKF
  obtain ⟨γ, hγ⟩ := hKE
  obtain ⟨β', hβ'⟩ := exists_natTrans_of_resolutions (Q₁ := W'.Q) (Q₂ := W''.Q)
    (P := fun X => IsProjectiveCplx X) (K := KF) (L := L) (T := termwise F hFb)
    (fun X => by
      obtain ⟨R, π, hR, hπ⟩ := exists_resolution_cplx C Q D ls' ν' hres' X
      exact ⟨R, π, hR, Localization.inverts W'.Q W' _
        ((scaledQuasiIso_iff C Q D ls' ν' π).2 hπ)⟩)
    (fun X X' hX _ h => exists_map_eq_of_isProjectiveCplx hX h)
    (fun X Y hX f g h => finTot_Q_map_eq ε s hs hΨ hΨb hε L rfl hX f g h) β
    (fun X hX => isIso_counit_app hres' β X hX) τ
    (fun X hX => Localization.inverts W''.Q W'' _ ((scaledQuasiIso_iff C Q D ls'' ν'' _).2
      (quasiIso_augmentation_cplx ε s hs hΨ hε X hX)))
  -- the counit of `KF` at the values of `G`
  have hβG : ∀ X, IsProjectiveCplx X → IsIso (β'.app ((termwise G hGb).obj X)) := by
    intro X hX
    obtain ⟨R, π, hR, hπ⟩ := exists_resolution_cplx C Q D ls' ν' hres' ((termwise G hGb).obj X)
    have : IsIso (W'.Q.map π) :=
      Localization.inverts W'.Q W' _ ((scaledQuasiIso_iff C Q D ls' ν' π).2 hπ)
    have : IsIso (W''.Q.map (L.map π)) := Localization.inverts W''.Q W'' _
      ((scaledQuasiIso_iff C Q D ls'' ν'' _).2 (quasiIso_total_map_of_rows forget s _
        (fun p q hq => hΨ (R.obj.X p) q hq) (fun p q hq => hΨ _ q hq)
        fun q => hrow q R X π hR hX hπ))
    have := hβ' R hR
    have hn : KF.map (W'.Q.map π) ≫ β'.app ((termwise G hGb).obj X) =
        β'.app R ≫ W''.Q.map (L.map π) := β'.naturality π
    have : IsIso (β'.app R ≫ W''.Q.map (L.map π)) := IsIso.comp_isIso' ‹_› ‹_›
    exact IsIso.of_isIso_fac_left hn
  -- the cohomology of `Ψ` at the values of `G`
  obtain ⟨ζ₀, hζ₀⟩ := exists_shift_to_comp_finTot forget s η hΨ
  let ζ : termwise E hEb ⋙ shiftComplex C Q D ls'' ν'' a t ⟶ termwise G hGb ⋙ L :=
    { app := fun X => ObjectProperty.homMk (ζ₀.app X.obj)
      naturality := fun X Y f => ObjectProperty.hom_ext _ (ζ₀.naturality f.hom) }
  have hζ : ∀ X, IsProjectiveCplx X → IsIso (W''.Q.map (ζ.app X)) := fun X hX => by
    obtain ⟨b, hb⟩ := exists_forall_isZero_X X
    exact Localization.inverts W''.Q W'' _ ((scaledQuasiIso_iff C Q D ls'' ν'' _).2
      (hζ₀ X.obj b hb fun i => hη _ (hX i)))
  let c (X : Cplx C Q D ls ν) :
      (KG ⋙ KF).obj (W.Q.obj X) ⟶ W''.Q.obj ((termwise G hGb ⋙ L).obj X) :=
    KF.map (α.app X) ≫ β'.app ((termwise G hGb).obj X)
  have hc : ∀ X, IsProjectiveCplx X → IsIso (c X) := fun X hX => by
    have := isIso_counit_app hres α X hX
    exact IsIso.comp_isIso' (Functor.map_isIso KF (α.app X)) (hβG X hX)
  refine nonempty_natIso_of_resolutions (Q₁ := W.Q) (P := fun X => IsProjectiveCplx X)
    (fun Y => ?_) (fun X X' hX _ h => exists_map_eq_of_isProjectiveCplx hX h)
    (fun X hX =>
      haveI := hc X hX
      haveI := hζ X hX
      haveI := isIso_counit_app hres γ X hX
      asIso (c X) ≪≫ (asIso (W''.Q.map (ζ.app X))).symm ≪≫
        ((shift C Q D ls'' ν'' a t).mapIso (asIso (γ.app X))).symm)
    fun X X' hX hX' g => ?_
  · obtain ⟨R, π, hR, hπ⟩ := exists_resolution_cplx C Q D ls ν hres Y.as.obj
    have : IsIso (W.Q.map π) :=
      Localization.inverts W.Q W _ ((scaledQuasiIso_iff C Q D ls ν π).2 hπ)
    exact ⟨R, hR, ⟨@asIso _ _ _ _ _ this⟩⟩
  · have := hζ X hX
    have := hζ X' hX'
    have := isIso_counit_app hres γ X hX
    have := isIso_counit_app hres γ X' hX'
    have h1 : (KG ⋙ KF).map (W.Q.map g) ≫ c X' =
        c X ≫ W''.Q.map ((termwise G hGb ⋙ L).map g) := by
      have hα' : KG.map (W.Q.map g) ≫ α.app X' = α.app X ≫ W'.Q.map ((termwise G hGb).map g) :=
        α.naturality g
      have hβ₀ : KF.map (W'.Q.map ((termwise G hGb).map g)) ≫
          β'.app ((termwise G hGb).obj X') = β'.app ((termwise G hGb).obj X) ≫
            W''.Q.map (L.map ((termwise G hGb).map g)) := β'.naturality ((termwise G hGb).map g)
      show KF.map (KG.map (W.Q.map g)) ≫ KF.map (α.app X') ≫ _ = _
      rw [← Category.assoc, ← KF.map_comp, hα', KF.map_comp, Category.assoc, hβ₀]
      exact (Category.assoc _ _ _).symm
    have h2 : W''.Q.map ((termwise G hGb ⋙ L).map g) ≫ inv (W''.Q.map (ζ.app X')) =
        inv (W''.Q.map (ζ.app X)) ≫
          W''.Q.map ((termwise E hEb ⋙ shiftComplex C Q D ls'' ν'' a t).map g) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← W''.Q.map_comp,
        ← W''.Q.map_comp, ζ.naturality]
    have h3 : (shift C Q D ls'' ν'' a t).map (W''.Q.map ((termwise E hEb).map g)) ≫
        inv ((shift C Q D ls'' ν'' a t).map (γ.app X')) =
        inv ((shift C Q D ls'' ν'' a t).map (γ.app X)) ≫
          (KE ⋙ shift C Q D ls'' ν'' a t).map (W.Q.map g) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← Functor.map_comp]
      exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ (γ.naturality g))).symm
    have h4 : (shift C Q D ls'' ν'' a t).map (W''.Q.map ((termwise E hEb).map g)) ≫
          (shift C Q D ls'' ν'' a t).map (inv (γ.app X')) =
        (shift C Q D ls'' ν'' a t).map (inv (γ.app X)) ≫
          (shift C Q D ls'' ν'' a t).map (KE.map (W.Q.map g)) := by
      rw [Functor.map_inv, Functor.map_inv, h3]
      rfl
    show (KG ⋙ KF).map (W.Q.map g) ≫ (c X' ≫ inv (W''.Q.map (ζ.app X')) ≫
        (shift C Q D ls'' ν'' a t).map (inv (γ.app X'))) =
      (c X ≫ inv (W''.Q.map (ζ.app X)) ≫ (shift C Q D ls'' ν'' a t).map (inv (γ.app X))) ≫
        (KE ⋙ shift C Q D ls'' ν'' a t).map (W.Q.map g)
    exact comp_three_squares h1 h2 h4

end Composite

end FloerLinks.Webster
