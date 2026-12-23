/-
The coefficients of the differentials on the fibres of a family of curves.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.FamilyPoints
import Canon.Lemmas.GromovWitten.BehrendFantechi.PrincipalResidue
import Canon.Lemmas.GromovWitten.PointSurface.LineCohomologyPullback
import Canon.Lemmas.GromovWitten.PointSurface.TwoOpenResidues
import Canon.Lemmas.StatementNotions.GromovWitten.PrincipalPart

/-!
# The coefficients of differentials as values of cohomology classes

Let `f` be a morphism from a flat family `C` of curves over `Spec A` to the projective line.  A
regular differential on a fibre with values in `f^* O(1)` has, at a smooth point `y`, coefficients
with respect to an étale coordinate.  They are the values of principal parts of `f^* O(-1)` at `y`.
So each coefficient is a combination of the values of finitely many classes of `H¹(C, f^* O(-1))`,
and the factors are functions of `y`.

## Main results

* `GromovWitten.exists_sum_lineCohomologyPullback_eq`
-/

open CategoryTheory AlgebraicGeometry Set FurtherNotions.StableMap StatementNotions
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open FurtherTheory (AnalyticPoints.map)
open GromovWitten.FixedMaps
open RiemannSurface (branches)
open StatementNotions.SchemePoints
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace

noncomputable section

namespace GromovWitten

variable {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}} {π : C ⟶ Spec (CommRingCat.of A)}
  {f : C ⟶ (projectiveLine ℂ).left} {V : C.Opens} {T : Γ(C, V)} {b : Bool}

/-- **The coefficients of the differentials on the fibres of a family** are values of finitely many
classes of the family, combined with functions of the point. -/
theorem exists_sum_lineCohomologyPullback_eq [IsSeparated π] [QuasiCompact π] [Flat π]
    (hf : f ≫ (projectiveLine ℂ).hom = (totalSpace π).hom)
    [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
    (hV : IsAffineOpen V) (hVf : V ≤ f ⁻¹ᵁ standardChart ℂ (cond b 1 0))
    (hT : (Polynomial.eval₂RingHom (Scheme.Modules.baseToSections π V).hom T).Etale) (k : ℕ) :
    ∃ (n : ℕ) (a : Fin n → Γ(C, V))
      (x : Fin n → Scheme.Modules.cohomologyModule π (pullbackTautologicalLine f) 1),
      ∀ {p : A →ₐ[ℂ] ℂ} {F : Over (Spec (CommRingCat.of ℂ))} [IsProper F.hom]
        (hF : ∀ z, HasAxesChart F.hom z) {c : F.left ⟶ C}
        (H : IsPullback c F.hom π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))))
        {φ : F ⟶ projectiveLine ℂ} (hφ : c ≫ f = φ.left)
        [HasDerivedCategory.{1} F.left.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)]
        {g d : ℕ} {m : StableMap g 0 d} {q : m.curve.carrier → analyticPoints F}
        (hq : StableMap.IsPointMap φ m q) {y : m.curve.carrier} (_ : y ∉ branches m.curve.node)
        (_ : AnalyticPoints.map (fibreInclusion H) (q y) ∈ pointsIn (X := totalSpace π) V)
        (θ : lineForms m.curve.node m.toFun 1),
        ∑ j, evalOrZero (a j) (AnalyticPoints.map (fibreInclusion H) (q y)) *
            hq.obstructionEquiv hF (lineCohomologyPullback π F.hom c H.w hφ (x j)) θ =
          taylorResidue b (fun z => evalOrZero T (AnalyticPoints.map (fibreInclusion H) (q z))) k y
            θ := by
  have := (isInvertible_pullbackTautologicalLine f).isQuasicoherent
  obtain ⟨n, a, x, h⟩ := Scheme.Modules.exists_twoOpenClass_eq_sum.{1, 1, 1, 1} hV hT
    ((pullbackTautologicalLine f).res hVf (tautologicalFrame f (cond b 1 0))) (k + 1)
  refine ⟨n, a, x, fun {p F} _ hF c H φ hφ _ _ g d m q hq y hy hyV θ => ?_⟩
  let z : analyticPoints (totalSpace π) := AnalyticPoints.map (fibreInclusion H) (q y)
  let yV : Γ(C, V) ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (evalHom (X := totalSpace π) z hyV)
  have hp : Scheme.Modules.baseToSections π V ≫ yV = CommRingCat.ofHom (p : A →+* ℂ) := by
    have hz : familyParameter π z = p := (range_fibre H).le ⟨q y, rfl⟩
    exact CommRingCat.hom_ext (RingHom.ext fun c =>
      (evalHom_appLE π hyV c).trans (DFunLike.congr_fun hz c))
  have H' : IsPullback c F.hom π (Spec.map (Scheme.Modules.baseToSections π V ≫ yV)) := by
    rw [hp]
    exact H
  obtain ⟨W₀, W₁, hW, hWV, s, -, hW₁, hs, hsum⟩ := h yV c F.hom H' (toHom (q y))
    (eq_specMap_evalHom (X := totalSpace π) hV z hyV).symm (toHom_comp _)
  let u := (Scheme.Modules.cohomologyFunctor F.hom 1).map (tautologicalPullback hφ)
  have hu (j) : u.hom (Scheme.Modules.cohomologyPullback π F.hom c H'.w _ 1 (x j)) =
      lineCohomologyPullback π F.hom c H.w hφ (x j) := by
    have h1 {σ : CommRingCat.of A ⟶ CommRingCat.of ℂ} (hσ : σ = CommRingCat.ofHom (p : A →+* ℂ))
        (w : c ≫ π = F.hom ≫ Spec.map σ) :
        u.hom (Scheme.Modules.cohomologyPullback π F.hom c w _ 1 (x j)) =
          lineCohomologyPullback π F.hom c H.w hφ (x j) := by
      subst hσ
      rfl
    exact h1 hp H'.w
  have h1 : Scheme.Modules.twoOpenClass F.hom (pullbackTautologicalLine φ.left) hW
      ((tautologicalPullback hφ).app _ s) = ∑ j, (evalHom (X := totalSpace π) z hyV (a j) : ℂ) •
        lineCohomologyPullback π F.hom c H.w hφ (x j) := by
    have h1 := (Scheme.Modules.cohomologyFunctor_map_twoOpenClass F.hom (tautologicalPullback hφ) hW
      hW le_rfl le_rfl s).symm.trans (congrArg u.hom hsum)
    rw [Scheme.Modules.res_self] at h1
    exact h1.trans ((map_sum u.hom _ _).trans (Finset.sum_congr rfl fun j _ =>
      (map_smul u.hom _ _).trans (congrArg _ (hu j))))
  have hpt (v) : q v ∉ pointsIn W₁ ↔ v = y := by
    have h2 : q v ∉ pointsIn W₁ ↔ basePoint (q v) ∈ range (toHom (q y)) := by
      rw [mem_pointsIn_iff, ← SetLike.mem_coe, hW₁, mem_compl_iff, not_not]
    rw [h2]
    refine ⟨fun ⟨w, hw⟩ => ?_, fun h => h ▸ ⟨default, rfl⟩⟩
    obtain rfl : w = default := @Subsingleton.elim (PrimeSpectrum ℂ) _ w _
    obtain rfl | ⟨k, hk⟩ := hq.isPointSurface.apply_eq_iff.1 (injective_basePoint hw)
    · rfl
    · obtain ⟨rfl, -⟩ | ⟨-, rfl⟩ := Sym2.eq_iff.1 hk
      exacts [absurd (.inl ⟨k, rfl⟩) hy, absurd (.inr ⟨k, rfl⟩) hy]
  have hset : {v | q v ∉ pointsIn W₁} = {y} := Set.ext hpt
  have h3 := hq.obstructionEquiv_twoOpenClass hF hW (fun v hv => by
    by_contra h
    exact hy ((hpt v).1 h ▸ hv)) (hset ▸ finite_singleton y)
      ((tautologicalPullback hφ).app _ s) θ
  rw [hset, finsum_mem_singleton, h1, map_sum, LinearMap.sum_apply] at h3
  have h4 := hq.isPointSurface.residueAt_principalPart (X := totalSpace π) (X' := F)
    (φ := Over.homMk f hf) (g := fibreInclusion H) hF hq.map_apply m.mdifferentiable.continuous hφ
    hW hWV hVf (T := T) (k := k) (s := s) (x := y)
    (by rw [evalOrZero_of_mem _ hyV]; exact hs) ((hpt y).2 rfl) (hset ▸ finite_singleton y) θ.2
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h3.trans h4)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, evalOrZero_of_mem _ hyV]

end GromovWitten
