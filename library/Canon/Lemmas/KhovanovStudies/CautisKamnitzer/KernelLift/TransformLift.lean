/-
Lifts of the underived transforms of kernels with lifts, checked cheaply.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.SquaresLift
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.TransformSystem
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorExact
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelLift.PullTensorTwist

/-!
# Lifts of the underived transforms of kernels with lifts

As in `CautisKamnitzer/Dots/TransformLift`: a sheaf on the product of two deformations on which the
two parameters act alike, flat over them and with special fibre a kernel `P`, makes the underived
transform of `P` a lift to the thickenings of complexes.  The twists are those of
`KernelLift/PullTensorTwist`, which are quick to check.

## Main definitions and results

* `KhovanovStudies.KernelLift.IsKernelLift`
* `KhovanovStudies.KernelLift.transformLift`, `KhovanovStudies.KernelLift.isFlat_transformLift`
-/

noncomputable section

open CategoryTheory CategoryTheory.Linear Category Limits DualNumber TrivSqZeroExt
  AlgebraicGeometry GradedRingDiagram CautisKamnitzer

open scoped TensorProduct

namespace KhovanovStudies.KernelLift

variable {N a b : ℕ} (ha : a < N) (hb : b < N) (c : Fin a → ℂ) (c' : Fin b → ℂ) (d : ℤ)
  (w : Fin 2 → ℤ) {P : (chartPair ha hb d w).Modules}
  {Pt : (deformedPair ha hb c c' d w).Modules}
  (p : Pt ⟶ (deformedProductImage ha hb c c' d w).directImage.obj P)

/-- A sheaf on the product of the deformations lifts the kernel `P`: it maps onto the direct image
of `P` with kernel the multiples of the parameter, which acts as the other one and kills only its
multiples. -/
structure IsKernelLift : Prop where
  surjective : ∀ B, Function.Surjective (p.hom.app B)
  exists_map_eq : ∀ (U : ChartSet a × ChartSet b) {j j' : ℤ} (hj : j' + -d = j)
    (x : Pt.obj.obj (⟨U, j⟩ : (deformedPair ha hb c c' d w).Site)), p.hom.app ⟨U, j⟩ x = 0 →
      ∃ y, Pt.obj.map (Site.homMk (w := j')
        (A := (⟨U, j⟩ : (deformedPair ha hb c c' d w).Site)) le_rfl
        (productEps_mem_piece ha hb c c' d w U hj)) y = x
  smul_exact : ∀ U, Function.Exact (fun z : Tot Pt U => productEps ha hb c c' d w U • z)
    fun z => productEps ha hb c c' d w U • z
  smul_eq : ∀ (U : ChartSet a × ChartSet b) (z : Tot Pt U),
    productEps ha hb c c' d w U • z = productEps' ha hb c c' d w U • z

instance : (chartSndSystem ha hb d w).Additive :=
  inferInstanceAs (sndSystem (X := chartDiagram ha.le d w) (Y := chartDiagram hb.le d w) chartPos
    (fun hS h => chartPos_mono hS h)).Additive

instance : (deformedSndSystem ha hb c c' d w).Additive :=
  inferInstanceAs (sndSystem (X := chartDeformation ha c d w) (Y := chartDeformation hb c' d w)
    chartPos (fun hS h => chartPos_mono hS h)).Additive

instance (s : Finset (Fin a → Fin 2)) : PreservesFiniteColimits
    (deformedSndSystem ha hb c c' d w ⋙
      (evaluation _ (chartDeformation hb c' d w).Modules).obj s) :=
  inferInstanceAs (PreservesFiniteColimits (sndSystem (X := chartDeformation ha c d w)
    (Y := chartDeformation hb c' d w) chartPos (fun hS h => chartPos_mono hS h) ⋙
      (evaluation _ _).obj s))

/-- Base change of the pullback from the first factor tensored with the lift. -/
theorem deformedProductImage_fst (A : ChartSet a) (U : ChartSet a × ChartSet b) (h : A ≤ U.1)
    (f : (chartDeformation ha c d w).ring A) :
    (deformedProductImage ha hb c c' d w).app U
        ((Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w)).app U
          ((chartDeformation ha c d w).res h f)) =
      (Map.fst (chartDiagram ha.le d w) (chartDiagram hb.le d w)).app U
        ((chartDiagram ha.le d w).res h ((chartDeformationImage ha c d w).app A f)) := by
  refine (deformedProductImage_app ha hb c c' d w U _).trans ?_
  refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
  exact congrArg₂ (· ⊗ₜ[ℂ] ·) ((chartDeformationImage ha c d w).natural h f).symm (map_one _)

variable {p} (hP : IsKernelLift ha hb c c' d w p)

include hP

/-- **Base change**: the transforms of direct images are direct images of transforms. -/
abbrev pullImageIso :
    (isPrincipalThickening_chartDeformation ha c d w).comorphism.directImage ⋙
        (Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w)).pullTensor Pt ≅
      (Map.fst (chartDiagram ha.le d w) (chartDiagram hb.le d w)).pullTensor P ⋙
        (deformedProductImage ha hb c c' d w).directImage :=
  pullTensorImageIso _ _ (isPrincipalThickening_chartDeformation ha c d w).comorphism
    (deformedProductImage ha hb c c' d w) p
    (fun _ _ => Iff.rfl) (fun A U h f => deformedProductImage_fst ha hb c c' d w A U h f)
    Function.bijective_id (fun _ _ h => h)
    (fun U => surjective_app_chartDeformationIncl ha c d w U) hP.surjective (-d)
    (deformationEps ha c d w) (fun U => eps_mem_piece ha c d w U)
    (fun h => deformedRes_eps ha c h) (fun _ => fst_eps)
    fun U _ _ hj x hx => hP.exists_map_eq U hj x hx

/-- The two parameters act alike in every weight. -/
theorem map_globalMulHom_eq (B : (deformedPair ha hb c c' d w).Site)
    (x : Pt.obj.obj ((Site.shiftWeight (-d)).obj B)) :
    Pt.obj.map (globalMulHom (productEps ha hb c c' d w) (epsLeft_mem_piece ha hb c c' d w) B) x =
      Pt.obj.map
        (globalMulHom (productEps' ha hb c c' d w) (productEps'_mem_piece ha hb c c' d w) B) x := by
  classical
  have hd : B.wt - -d + -d = B.wt := by omega
  have h := hP.smul_eq B.pos (totOf Pt B.pos (B.wt - -d) x)
  rw [smul_totOf hd (epsLeft_mem_piece ha hb c c' d w B.pos) x,
    smul_totOf hd (productEps'_mem_piece ha hb c c' d w B.pos) x] at h
  have h' := congrArg
    (DirectSum.component ℂ ℤ (fun e => Pt.obj.obj (⟨B.pos, e⟩ : _)) B.wt) h
  rwa [DirectSum.component.lof_self, DirectSum.component.lof_self] at h'

/-- **Multiplication by the parameter goes to multiplication by the parameter.** -/
theorem pullTensor_map_actNatTrans (M : (chartDeformation ha c d w).Modules) :
    ((Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w)).pullTensor Pt).map
        ((isPrincipalThickening_chartDeformation ha c d w).actNatTrans.app M) =
      (pullTensorTwistIso (Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w))
          Pt (-d)).hom.app M ≫
        (productEpsTwist ha hb c c' d w).app
          (((Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w)).pullTensor Pt).obj
            M) := by
  have hres : ∀ {U V : ChartSet a × ChartSet b} (h : U ≤ V),
      (deformedPair ha hb c c' d w).res h (productEps ha hb c c' d w U) =
        productEps ha hb c c' d w V := fun h => res_epsLeft ha hb c c' h
  have hφ : ∀ U : ChartSet a × ChartSet b,
      (Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w)).app U
        (deformationEps ha c d w U.1) = productEps ha hb c c' d w U := fun _ => rfl
  have hmap := pullTensor_map_mulTwist
    (Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w)) Pt
    (isPrincipalThickening_chartDeformation ha c d w).mem_piece
    (isPrincipalThickening_chartDeformation ha c d w).res_eta
    (η := productEps ha hb c c' d w) (epsLeft_mem_piece ha hb c c' d w) hres hφ M
  have hswap := mulTwist_pullTensor_eq
    (Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w)) Pt
    (η := productEps ha hb c c' d w) (η' := productEps' ha hb c c' d w)
    (epsLeft_mem_piece ha hb c c' d w) hres (productEps'_mem_piece ha hb c c' d w)
    (res_productEps' ha hb c c' d w) (map_globalMulHom_eq ha hb c c' d w hP) M
  exact hmap.trans (congrArg (_ ≫ ·) hswap)

omit hP in
/-- **The twists agree through restriction over the charts.** -/
theorem sndSystem_map_twistImage (Y : (chartPair ha hb d w).Modules) :
    (deformedSndSystem ha hb c c' d w).map
          (((deformedProductImage ha hb c c' d w).twistImage (-d)).hom.app Y) ≫
        (sndImageIso ha hb c c' d w).hom.app (((chartPair ha hb d w).twist (-d)).obj Y) ≫
        ((Functor.whiskeringRight _ _ _).obj (chartDeformationImage hb c' d w).directImage).map
          ((twistSndSystemIso (-d) chartPos fun hS h => chartPos_mono hS h).hom.app Y) =
      (twistSndSystemIso (-d) chartPos fun hS h => chartPos_mono hS h).hom.app
          ((deformedProductImage ha hb c c' d w).directImage.obj Y) ≫
        ((Functor.whiskeringRight _ _ _).obj ((chartDeformation hb c' d w).twist (-d))).map
          ((sndImageIso ha hb c c' d w).hom.app Y) ≫
        Functor.whiskerLeft ((chartSndSystem ha hb d w).obj Y)
          ((chartDeformationImage hb c' d w).twistImage (-d)).hom :=
  NatTrans.ext <| funext fun _ => ObjectProperty.hom_ext _ <| NatTrans.ext <|
    funext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun _ => rfl

/-- **The lift of the underived transform.** -/
def transformLift [LinearOrder (Fin a → Fin 2)] :
    SquareZeroThickening.Lift ((deformedThickening ha c d w).mapComplexes (ComplexShape.up ℤ))
      ((deformedThickening hb c' d w).mapComplexes (ComplexShape.up ℤ)) :=
  (isPrincipalThickening_chartDeformation ha c d w).squaresLift
    (isPrincipalThickening_chartDeformation hb c' d w)
    (AlternatingCech.isUpperFamily_nonemptyFamily (Fin a → Fin 2))
    (F := (Map.fst (chartDiagram ha.le d w) (chartDiagram hb.le d w)).pullTensor P)
    (F' := (Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w)).pullTensor Pt)
    (S := chartSndSystem ha hb d w) (S' := deformedSndSystem ha hb c c' d w)
    (pullImageIso ha hb c c' d w hP) (sndImageIso ha hb c c' d w)
    (pullTensorTwistIso (Map.fst (chartDiagram ha.le d w) (chartDiagram hb.le d w)) P (-d))
    (twistSndSystemIso (-d) chartPos fun hS h => chartPos_mono hS h)
    (pullTensorTwistIso (Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w)) Pt (-d))
    (twistSndSystemIso (-d) chartPos fun hS h => chartPos_mono hS h)
    (productEpsTwist ha hb c c' d w) (pullTensor_map_actNatTrans ha hb c c' d w hP)
    (sndSystem_map_mulTwist ha hb c c' d w)
    ((deformedProductImage ha hb c c' d w).twistImage (-d)).hom
    (fun M =>
      pullTensorTwistIso_comp_pullTensorImageIso
        (Map.fst (chartDiagram ha.le d w) (chartDiagram hb.le d w)) (-d)
        (Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w))
        (isPrincipalThickening_chartDeformation ha c d w).comorphism
        (deformedProductImage ha hb c c' d w) p
        (fun _ _ => Iff.rfl) (fun A U h f => deformedProductImage_fst ha hb c c' d w A U h f)
        Function.bijective_id (fun _ _ h => h)
        (fun U => surjective_app_chartDeformationIncl ha c d w U) hP.surjective (-d)
        (deformationEps ha c d w) (fun U => eps_mem_piece ha c d w U)
        (fun h => deformedRes_eps ha c h) (fun _ => fst_eps)
        (fun U _ _ hj x hx => hP.exists_map_eq U hj x hx) M)
    (sndSystem_map_twistImage ha hb c c' d w)

/-- **Its values on complexes flat on every open are flat.** -/
theorem isFlat_transformLift [LinearOrder (Fin a → Fin 2)]
    {K : CochainComplex (chartDeformation ha c d w).Modules ℤ}
    (hK : ∀ q, IsOpenwiseFlat (K.X q)) :
    ((deformedThickening hb c' d w).mapComplexes (ComplexShape.up ℤ)).IsFlat
      ((transformLift ha hb c c' d w hP).G'.obj K) := by
  unfold transformLift
  refine IsPrincipalThickening.isFlat_squaresLift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun S _ q => ?_
  refine isFlat_sndSystem_obj ha hb c c' d w _ (fun U z hz => ?_) S
  have e : (fun v : Tot Pt U => productEps' ha hb c c' d w U • v) =
      fun v => productEps ha hb c c' d w U • v := funext fun v => (hP.smul_eq U v).symm
  have h : Function.Exact (fun v : Tot Pt U => productEps' ha hb c c' d w U • v)
      fun v => productEps' ha hb c c' d w U • v := by
    rw [e]
    exact hP.smul_exact U
  exact ((Map.smulExact_tot_pullTensor
    (Map.fst (chartDeformation ha c d w) (chartDeformation hb c' d w)) Pt U (hK q U.1)
    (productEps' ha hb c c' d w U) h) z).1 hz

end KhovanovStudies.KernelLift

end
