/-
Finite signed counts of a balanced diagram at generic paths.
-/
import Canon.Lemmas.FurtherNotions.SuturedPaths.DiscSigns
import Canon.Lemmas.FurtherNotions.SuturedPaths.Weights
import Canon.Lemmas.Sutured.HomologyEndpoints

/-!
# Finite signed counts

At generic paths of an admissible balanced diagram finitely many discs are counted between two
generators, and every coherent system of orientations gives each of them the sign `1` or `-1`.  So
the coefficients of the differential are finite signed counts (Juhász, *Holomorphic discs and
sutured manifolds*, p.17).

## Main results

* `FurtherNotions.SuturedPaths.holdsForGenericPath_finite_and_diskSign`: finiteness and the signs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FarFloer.Based

noncomputable section

namespace FurtherNotions.SuturedPaths

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- **Finite signed counts.**  At generic paths finitely many discs are counted between two
generators, each with the sign `1` or `-1`. -/
theorem holdsForGenericPath_finite_and_diskSign (hD : D.IsAdmissible) (or : T.Orientations) :
    T.HoldsForGenericPath fun J => ∀ x y : D.Generator,
      Finite (Σ φ : {φ // D.IsCounted x y φ}, unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ.1) ∧
      ∀ φ, D.IsCounted x y φ → ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
        or.diskSign J.1 φ O = 1 ∨ or.diskSign J.1 φ O = -1 := by
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · have hno := D.not_isCounted_of_size_eq_zero hs
    refine SurfaceFloerData.holdsForGenericPath_of_forall fun J x y =>
      ⟨?_, fun φ hφ => (hno x y φ hφ).elim⟩
    have : IsEmpty {φ // D.IsCounted x y φ} := ⟨fun φ => hno x y φ.1 φ.2⟩
    infer_instance
  obtain ⟨K, hK, hV, hout⟩ := D.exists_compact_inner T
  obtain ⟨C⟩ := D.exists_capping hK
  obtain ⟨o', r, -, hw⟩ := exists_weightedSystem C hs hK hV hout or
  obtain ⟨A, hAp, -, hgen⟩ := exists_cappedData C hK hV hs
  have hp : (2 : ENNReal) < 4 := Orientation.two_lt_four
  have hp' : (4 : ENNReal) ≠ ⊤ := Orientation.four_ne_top
  refine hgen _ _ (holdsForGenericPath_isHatRegular A hp hp') fun J J₁ he hr₁ x y => ?_
  have hr := isHatRegular_congr he hr₁
  have hbij := C.bijOn_image_pushDisk hK hV hout J x y
  constructor
  · have := finite_hatOrbit A hp hp' (isAdmissible_cappedDiagram C hs hD) (hAp J) hr
      (C.generatorEquiv x) (C.generatorEquiv y)
    have hex : ∀ t : (Σ φ : {φ // D.IsCounted x y φ},
        unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ.1),
        ∃ t' : HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1) (C.generatorEquiv x)
          (C.generatorEquiv y), t'.2.1 = Stab.pushDisk C.map (C.generatorEquiv x).1 '' t.2.1 := by
      intro t
      obtain ⟨φ', ⟨h1, -, h3⟩, hO⟩ := hbij.mapsTo ⟨t.1.1, ⟨(t.1.2.1 1).2 rfl, t.1.2⟩, t.2.2⟩
      exact ⟨⟨⟨φ', h3, h1⟩, ⟨_, hO⟩⟩, rfl⟩
    choose e he using hex
    refine Finite.of_injective e fun t t' h => ?_
    obtain ⟨⟨φ, hφ⟩, O, hO⟩ := t
    obtain ⟨⟨φ', hφ'⟩, O', hO'⟩ := t'
    obtain rfl : O = O' := hbij.injOn ⟨φ, ⟨(hφ.1 1).2 rfl, hφ⟩, hO⟩
      ⟨φ', ⟨(hφ'.1 1).2 rfl, hφ'⟩, hO'⟩ (((he ⟨⟨φ, hφ⟩, O, hO⟩).symm.trans
        (congrArg (fun s => s.2.1) h)).trans (he ⟨⟨φ', hφ'⟩, O', hO'⟩))
    obtain rfl := Stab.eq_of_mem_unparametrizedModuli hO hO'
    rfl
  · rintro φ hφ O ⟨u, hu, rfl⟩
    obtain ⟨-, hW, hcls, hol⟩ := id hu
    have hus := C.forall_mem_source hV hout J hW hol (hcls.symm ▸ hφ)
    obtain ⟨φ', ⟨h1, -, h3⟩, hO⟩ := hbij.mapsTo ⟨φ, ⟨(hφ.1 1).2 rfl, hφ⟩, ⟨u, hu, rfl⟩⟩
    dsimp only at hO
    rw [Stab.image_pushDisk_orbit hus] at hO
    rw [hw J x y φ hφ u hu φ' (GLUB.eq_setOf_isTranslate hO (IsTranslate.refl _)).2]
    exact Int.isUnit_iff.1 ((Units.isUnit _).mul (Int.isUnit_iff.2 (diskSign_eq_one_or A hp hp'
      (fun _ h => isTamedPath A.toNearlySymmetricData h) o' (hAp J) h1
      (fun v hv => isRegularDisc_of_isMaslovIndex A (hAp J) hr h3 h1 one_ne_zero hv) hO)))

end FurtherNotions.SuturedPaths
