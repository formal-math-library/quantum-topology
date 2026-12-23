/-
A composite of two derived functors with the first resolved by a finite complex of functors.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.DerivedComposite
import Canon.Lemmas.FloerLinks.Webster.Moves.TruncatedComposite

/-!
# A composite of derived functors through a resolution of the first

Let `G`, `F` and `E` be functors between the modules of blocks, and `Ψ` a finite complex of
functors that resolves `G` on projective modules by modules acyclic for `F`. If `F (Ψ M)` has the
shifted `E M` as its only cohomology, in one degree and naturally in the projective module `M`,
then the composite of the left derived functors of `G` and `F` is that of `E` followed by the
shift. For `F` the tensor product with a bimodule the terms of `Ψ` need only have no higher `Tor`
against it, as the last term of a resolution cut off at a finite degree.

## Main results

* `FloerLinks.Webster.nonempty_iso_shift_of_first_resolution`
* `FloerLinks.Webster.nonempty_derivedTensor_comp_shift_iso`
-/

universe u v

open CategoryTheory Limits ComplexShape HomologicalComplex₂
open scoped ZeroObject

noncomputable section

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' l'' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
  {ls'' : Fin l'' → I → ℕ} {ν'' : Multiset I}

section Composite

variable {G : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [G.Additive] {hGb : IsDegreeBounded C Q D G}
  {F : Mod C Q D ls' ν' ⥤ Mod C Q D ls'' ν''} [F.Additive] {hFb : IsDegreeBounded C Q D F}
  {E : Mod C Q D ls ν ⥤ Mod C Q D ls'' ν''} [E.Additive] {hEb : IsDegreeBounded C Q D E}
  {Ψ : Mod C Q D ls ν ⥤ CochainComplex (Mod C Q D ls' ν') ℤ} [Ψ.Additive] [HasTotals Ψ]
  (ε : Ψ ⟶ G ⋙ HomologicalComplex.single _ (up ℤ) 0) (s : Finset ℤ) (a t : ℤ)
  (η : placedAt (E ⋙ gradingShift C Q D ls'' ν'' (-a)) t ⟶
    Ψ ⋙ F.mapHomologicalComplex (up ℤ))

include ε η in
/-- **A composite concentrated in one degree, by a resolution of the first functor**: if the finite
complex `Ψ` resolves `G` on projective modules, `F` keeps resolutions of its totalisations on
complexes of projectives, and `η` identifies the cohomology of `F (Ψ M)` with the shifted value
`E M` in the one degree `-t` for projective `M`, then the composite of left derived functors of `G`
and `F` is a left derived functor of `E` followed by the shift `(a)[t]`. -/
theorem nonempty_iso_shift_of_first_resolution (hres : HasUpperResolutions C Q D ls ν)
    (hres' : HasUpperResolutions C Q D ls' ν') (hs : (0 : ℤ) ∈ s)
    (hΨ : ∀ (M : Mod C Q D ls ν) (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q))
    (hΨb : ∀ q, IsDegreeBounded C Q D (Ψ ⋙ HomologicalComplex.eval _ (up ℤ) q))
    (hε : ∀ M : Mod C Q D ls ν, Projective M → QuasiIso (ε.app M))
    (hadapt : ∀ (X : Cplx C Q D ls ν) (R : Cplx C Q D ls' ν')
      (π : R.obj ⟶ (finTot Ψ).obj X.obj), IsProjectiveCplx X → IsProjectiveCplx R →
        QuasiIso π → QuasiIso ((F.mapHomologicalComplex (up ℤ)).map π))
    (hη : ∀ M : Mod C Q D ls ν, Projective M → QuasiIso (η.app M))
    {KG : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {KF : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    {KE : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    (hKG : IsLeftDerived G hGb KG) (hKF : IsLeftDerived F hFb KF)
    (hKE : IsLeftDerived E hEb KE) :
    Nonempty (KG ⋙ KF ≅ KE ⋙ shift C Q D ls'' ν'' a t) := by
  classical
  let W := scaledQuasiIso C Q D ls ν
  let W' := scaledQuasiIso C Q D ls' ν'
  let W'' := scaledQuasiIso C Q D ls'' ν''
  let forget := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls'' ν''
  have := preservesHomology_forget C Q D ls'' ν''
  let L : Cplx C Q D ls ν ⥤ Cplx C Q D ls' ν' :=
    ObjectProperty.lift _ ((scaledComplexes C Q D ls ν).ι ⋙ finTot Ψ) fun X =>
      scaledComplexes_finTot Ψ s hΨ hΨb X.property
  let τ : L ⟶ termwise G hGb :=
    { app := fun X => ObjectProperty.homMk ((augmentation ε).app X.obj)
      naturality := fun X Y f => ObjectProperty.hom_ext _ ((augmentation ε).naturality f.hom) }
  have hτ : ∀ X, IsProjectiveCplx X → IsIso (W'.Q.map (τ.app X)) := fun X hX =>
    Localization.inverts W'.Q W' _ ((scaledQuasiIso_iff C Q D ls' ν' _).2
      (quasiIso_augmentation_cplx ε s hs hΨ hε X hX))
  obtain ⟨α, hα⟩ := hKG
  obtain ⟨β, hβ⟩ := hKF
  obtain ⟨γ, hγ⟩ := hKE
  obtain ⟨ζ₀, hζ₀⟩ := exists_shift_to_finTot_comp forget s η hΨ
  let ζ : termwise E hEb ⋙ shiftComplex C Q D ls'' ν'' a t ⟶ L ⋙ termwise F hFb :=
    { app := fun X => ObjectProperty.homMk (ζ₀.app X.obj)
      naturality := fun X Y f => ObjectProperty.hom_ext _ (ζ₀.naturality f.hom) }
  have hζ : ∀ X, IsProjectiveCplx X → IsIso (W''.Q.map (ζ.app X)) := fun X hX => by
    obtain ⟨b, hb⟩ := exists_forall_isZero_X X
    exact Localization.inverts W''.Q W'' _ ((scaledQuasiIso_iff C Q D ls'' ν'' _).2
      (hζ₀ X.obj b hb fun i => hη _ (hX i)))
  have hβL : ∀ X, IsProjectiveCplx X → IsIso (β.app (L.obj X)) := fun X hX => by
    obtain ⟨R, π, hR, hπ⟩ := exists_resolution_cplx C Q D ls' ν' hres' (L.obj X)
    have := isIso_counit_app hres' β R hR
    have : IsIso (W'.Q.map π) :=
      Localization.inverts W'.Q W' _ ((scaledQuasiIso_iff C Q D ls' ν' π).2 hπ)
    have : IsIso ((W'.Q ⋙ KF).map π) := inferInstanceAs (IsIso (KF.map (W'.Q.map π)))
    have : IsIso ((termwise F hFb ⋙ W''.Q).map π) := Localization.inverts W''.Q W'' _
      ((scaledQuasiIso_iff C Q D ls'' ν'' _).2 (hadapt X R π.hom hX hR hπ))
    exact IsIso.of_isIso_fac_left (β.naturality π)
  refine nonempty_natIso_of_resolutions (Q₁ := W.Q) (P := fun X => IsProjectiveCplx X)
    (fun Y => ?_) (fun X X' hX _ h => exists_map_eq_of_isProjectiveCplx hX h)
    (fun X hX =>
      haveI := hτ X hX
      haveI := hζ X hX
      haveI := isIso_counit_app hres α X hX
      haveI := isIso_counit_app hres γ X hX
      haveI := hβL X hX
      KF.mapIso (asIso (α.app X) ≪≫ (asIso (W'.Q.map (τ.app X))).symm) ≪≫
        asIso (β.app (L.obj X)) ≪≫ (asIso (W''.Q.map (ζ.app X))).symm ≪≫
          ((shift C Q D ls'' ν'' a t).mapIso (asIso (γ.app X))).symm)
    fun X X' hX hX' g => ?_
  · obtain ⟨R, π, hR, hπ⟩ := exists_resolution_cplx C Q D ls ν hres Y.as.obj
    have : IsIso (W.Q.map π) :=
      Localization.inverts W.Q W _ ((scaledQuasiIso_iff C Q D ls ν π).2 hπ)
    exact ⟨R, hR, ⟨@asIso _ _ _ _ _ this⟩⟩
  · have := hτ X hX
    have := hτ X' hX'
    have := hζ X hX
    have := hζ X' hX'
    have := isIso_counit_app hres γ X hX
    have := isIso_counit_app hres γ X' hX'
    have h2 : W'.Q.map ((termwise G hGb).map g) ≫ inv (W'.Q.map (τ.app X')) =
        inv (W'.Q.map (τ.app X)) ≫ W'.Q.map (L.map g) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← W'.Q.map_comp, ← W'.Q.map_comp,
        τ.naturality]
    have h12 : KF.map (KG.map (W.Q.map g)) ≫ KF.map (α.app X' ≫ inv (W'.Q.map (τ.app X'))) =
        KF.map (α.app X ≫ inv (W'.Q.map (τ.app X))) ≫ KF.map (W'.Q.map (L.map g)) := by
      refine (KF.map_comp _ _).symm.trans ((congrArg KF.map ?_).trans (KF.map_comp _ _))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (α.naturality g)).trans
        ((Category.assoc _ _ _).trans ((congrArg (α.app X ≫ ·) h2).trans
          (Category.assoc _ _ _).symm)))
    have h3 : W''.Q.map ((L ⋙ termwise F hFb).map g) ≫ inv (W''.Q.map (ζ.app X')) =
        inv (W''.Q.map (ζ.app X)) ≫
          W''.Q.map ((termwise E hEb ⋙ shiftComplex C Q D ls'' ν'' a t).map g) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← W''.Q.map_comp,
        ← W''.Q.map_comp, ζ.naturality]
    have h4 : (shift C Q D ls'' ν'' a t).map (W''.Q.map ((termwise E hEb).map g)) ≫
          (shift C Q D ls'' ν'' a t).map (inv (γ.app X')) =
        (shift C Q D ls'' ν'' a t).map (inv (γ.app X)) ≫
          (shift C Q D ls'' ν'' a t).map (KE.map (W.Q.map g)) := by
      refine ((shift C Q D ls'' ν'' a t).map_comp _ _).symm.trans
        ((congrArg (shift C Q D ls'' ν'' a t).map ?_).trans (Functor.map_comp _ _ _))
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (γ.naturality g).symm
    have h34 : W''.Q.map ((L ⋙ termwise F hFb).map g) ≫ (inv (W''.Q.map (ζ.app X')) ≫
          (shift C Q D ls'' ν'' a t).map (inv (γ.app X'))) =
        (inv (W''.Q.map (ζ.app X)) ≫ (shift C Q D ls'' ν'' a t).map (inv (γ.app X))) ≫
          (shift C Q D ls'' ν'' a t).map (KE.map (W.Q.map g)) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans ((Category.assoc _ _ _).trans
        ((congrArg (inv (W''.Q.map (ζ.app X)) ≫ ·) h4).trans (Category.assoc _ _ _).symm)))
    exact comp_three_squares h12 (β.naturality (L.map g)) h34

end Composite

section Tensor

variable (H : RightGradedModuleCat.GradedBimodule (grading C Q D ls' ν') (grading C Q D ls'' ν'') ℤ)

/-- A module whose identity factors through finitely many modules without higher `Tor` has none. -/
theorem torAcyclicModules_of_sum {ι : Type*} {M : Mod C Q D ls' ν'} (t : Finset ι)
    (Y : ι → Mod C Q D ls' ν') (f : ∀ i, M ⟶ Y i) (g : ∀ i, Y i ⟶ M)
    (hY : ∀ i ∈ t, torAcyclicModules H (Y i)) (hsum : ∑ i ∈ t, f i ≫ g i = 𝟙 M) :
    torAcyclicModules H M := by
  classical
  have key : ∃ (N : Mod C Q D ls' ν') (a : M ⟶ N) (b : N ⟶ M),
      torAcyclicModules H N ∧ a ≫ b = ∑ i ∈ t, f i ≫ g i := by
    clear hsum
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨0, 0, 0, torAcyclicModules_of_isZero H _ (isZero_zero _), by simp⟩
    | insert i t hi ih =>
      obtain ⟨N, a, b, hN, hab⟩ := ih fun j hj => hY j (Finset.mem_insert_of_mem hj)
      refine ⟨Y i ⊞ N, biprod.lift (f i) a, biprod.desc (g i) b,
        torAcyclicModules_biprod H (hY i (Finset.mem_insert_self _ _)) hN, ?_⟩
      rw [biprod.lift_desc, hab, Finset.sum_insert hi]
  obtain ⟨N, a, b, hN, hab⟩ := key
  exact fun n => (hN n).of_retract_left (asRightLinear a) (asRightLinear b)
    (LinearMap.ext fun x => congrArg (fun φ : M ⟶ M => φ.hom.1 x) (hab.trans hsum))

/-- The totalisation of finitely many rows without higher `Tor` has terms without higher `Tor`. -/
theorem torAcyclicModules_finTot_X (Ψ : Mod C Q D ls ν ⥤ CochainComplex (Mod C Q D ls' ν') ℤ)
    [Ψ.Additive] [HasTotals Ψ] (s : Finset ℤ)
    (hs : ∀ M q, q ∉ s → IsZero ((Ψ.obj M).X q)) (X : CochainComplex (Mod C Q D ls ν) ℤ)
    (hX : ∀ i, ∀ q ∈ s, torAcyclicModules H ((Ψ.obj (X.X i)).X q)) (n : ℤ) :
    torAcyclicModules H (((finTot Ψ).obj X).X n) := by
  classical
  refine torAcyclicModules_of_sum H (s.image (n - ·))
    (fun p => (Ψ.obj (X.X p)).X (n - p))
    (fun p => totalProjection ((Ψ.mapHomologicalComplex (up ℤ)).obj X) n p)
    (fun p => ιTotal ((Ψ.mapHomologicalComplex (up ℤ)).obj X) (up ℤ) p (n - p) n
      (add_sub_cancel p n)) (fun p hp => ?_)
    (sum_totalProjection_ιTotal ((Ψ.mapHomologicalComplex (up ℤ)).obj X)
      fun p hp => hs _ _ fun h => hp (Finset.mem_image.2 ⟨n - p, h, sub_sub_cancel n p⟩))
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  rw [sub_sub_cancel]
  exact hX _ q hq

variable [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls' ν') H.carrier)]
  {G : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [G.Additive] {hGb : IsDegreeBounded C Q D G}
  {E : Mod C Q D ls ν ⥤ Mod C Q D ls'' ν''} [E.Additive] {hEb : IsDegreeBounded C Q D E}
  {Ψ : Mod C Q D ls ν ⥤ CochainComplex (Mod C Q D ls' ν') ℤ} [Ψ.Additive] [HasTotals Ψ]
  (ε : Ψ ⟶ G ⋙ HomologicalComplex.single _ (up ℤ) 0) (s : Finset ℤ) (a t : ℤ)
  (η : placedAt (E ⋙ gradingShift C Q D ls'' ν'' (-a)) t ⟶
    Ψ ⋙ (tensorWith H).mapHomologicalComplex (up ℤ))

include ε η in
/-- **A derived tensor product after a derived functor, concentrated in one degree**: if the
finite complex `Ψ` resolves `G` on projective modules by modules without higher `Tor` against
`H`, and `η` identifies the cohomology of `Ψ M ⊗ H` with the shifted `E M` in the one degree
`-t` for projective `M`, then the derived functor of `G` followed by the derived tensor product
with `H` is a left derived functor of `E` followed by the shift `(a)[t]`. -/
theorem nonempty_derivedTensor_comp_shift_iso (hres : HasUpperResolutions C Q D ls ν)
    (hres' : HasUpperResolutions C Q D ls' ν') (hs : (0 : ℤ) ∈ s)
    (hΨ : ∀ (M : Mod C Q D ls ν) (q : ℤ), q ∉ s → IsZero ((Ψ.obj M).X q))
    (hΨb : ∀ q, IsDegreeBounded C Q D (Ψ ⋙ HomologicalComplex.eval _ (up ℤ) q))
    (hε : ∀ M : Mod C Q D ls ν, Projective M → QuasiIso (ε.app M))
    (hacyc : ∀ M : Mod C Q D ls ν, Projective M → ∀ q ∈ s,
      torAcyclicModules H ((Ψ.obj M).X q))
    (hη : ∀ M : Mod C Q D ls ν, Projective M → QuasiIso (η.app M))
    {KG : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {KF : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    {KE : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls'' ν''}
    (hKG : IsLeftDerived G hGb KG) (hKF : IsDerivedTensor H KF)
    (hKE : IsLeftDerived E hEb KE) :
    Nonempty (KG ⋙ KF ≅ KE ⋙ shift C Q D ls'' ν'' a t) := by
  obtain ⟨_, hKF⟩ := hKF
  refine nonempty_iso_shift_of_first_resolution ε s a t η hres hres' hs hΨ hΨb hε
    (fun X R π hX hR hπ => ?_) hη hKG hKF hKE
  exact quasiIso_tensorWith_map H
    (ObjectProperty.homMk π : R ⟶ ⟨_, scaledComplexes_finTot Ψ s hΨ hΨb X.property⟩) hπ
    (fun i => haveI := hR i; torAcyclicModules_of_projective H _)
    (torAcyclicModules_finTot_X H Ψ s hΨ X.obj fun i => hacyc _ (hX i))

end Tensor

end FloerLinks.Webster

end
