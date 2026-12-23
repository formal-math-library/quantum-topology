/-
Lemmas only: the signed complex of a diagram of a knot that counts the disks off both basepoints.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerAnalysis.Grid.OneGeneratorTau
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherNotions.KnotFloer.CyclesModBoundaries
import Canon.Lemmas.FurtherNotions.KnotFloer.EulerSum
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.HatAtBasepoints
import Canon.FurtherNotions.KnotFloer.HatHomology

/-!
# The differential off both basepoints

On an admissible diagram the signed differential that counts the disks off the first basepoint
squares to zero for a generic path.  It does not raise the Alexander grading, and its part that
keeps this grading counts the disks off both basepoints, so this part squares to zero too, with
coefficients in any ring.  The Euler characteristic of its homology is the signed count of the
generators.

## Main results

* `FurtherNotions.LinkKnotFloer.holdsForGenericPath_differential_comp_self`: the square.
* `FurtherNotions.LinkKnotFloer.holdsForGenericPath_piece`: the homology.
-/

open Set Finsupp HeegaardFloer FloerAnalysis
open FurtherNotions.KnotFloer (IsHatHomology.count IsHatHomology.differential IsHatHomology.piece)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- The part of a differential over the integers that keeps the levels is a differential over every
ring. -/
theorem comp_self_eq_zero_of_entries {G G' R : Type*} [Finite G] [CommRing R]
    {δ : (G →₀ R) →ₗ[R] (G →₀ R)} {d : (G' →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)} {e : G ≃ G'} {c : G → G → ℤ}
    {A : G → ℤ} (hd : d ∘ₗ d = 0) (hδ : ∀ x y, δ (single x 1) y = c x y)
    (hc : ∀ x y, A x = A y → c x y = d (single (e x) 1) (e y)) (hc' : ∀ x y, A x ≠ A y → c x y = 0)
    (hA : ∀ x y, d (single (e x) 1) (e y) ≠ 0 → A y ≤ A x) : δ ∘ₗ δ = 0 := by
  have := Fintype.ofFinite G
  have := Fintype.ofEquiv G e
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
  change δ (δ (single x 1)) z = 0
  have hsum : ∑ y, c x y * c y z = 0 := by
    by_cases hxz : A x = A z
    · refine Eq.trans ?_ ((comp_apply_single d d (e x) (e z)).symm.trans
        (DFunLike.congr_fun (LinearMap.congr_fun hd (single (e x) 1)) (e z)))
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : A x = A y
      · rw [hc _ _ hxy, hc _ _ (hxy.symm.trans hxz)]
      · rw [hc' _ _ hxy, zero_mul]
        by_contra hne
        exact hxy (le_antisymm (hxz.trans_le (hA _ _ (right_ne_zero_of_mul (Ne.symm hne))))
          (hA _ _ (left_ne_zero_of_mul (Ne.symm hne))))
    · refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : A x = A y
      · rw [hc' y z fun hyz => hxz (hxy.trans hyz), mul_zero]
      · rw [hc' _ _ hxy, zero_mul]
  rw [comp_apply_single, ← Int.cast_zero, ← hsum, Int.cast_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [hδ, hδ, Int.cast_mul]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}
  {M A : D.Generator → ℤ}

/-- The differential of the complex with coefficients in `R` that counts the disks off both
basepoints, with the signs of the system `or`. -/
abbrev bothDifferential (R : Type*) [CommRing R] (or : D.Orientations) (J : D.StructurePath)
    (z : D.Surface) : (D.Generator →₀ R) →ₗ[R] (D.Generator →₀ R) :=
  IsHatHomology.differential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
    D.basepoint z J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) R

theorem bothDifferential_single_apply {R : Type*} [CommRing R] (or : D.Orientations)
    (J : D.StructurePath) (x y : D.Generator) :
    bothDifferential R or J z (single x 1) y =
      (IsHatHomology.count SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        D.basepoint z J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) x y : ℤ) := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
    torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := this
  exact BrokenCount.linearCombination_single_apply _ x y

/-- A non-zero entry has a class counted off both basepoints. -/
theorem exists_of_count_ne_zero {or : D.Orientations} {J : D.StructurePath} {x y : D.Generator}
    (h : IsHatHomology.count SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint z J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) x y ≠ 0) :
    ∃ φ : WhitneyClass (torus.model SymmetricProductSpace.mk (range ∘ D.lower))
        (torus.model SymmetricProductSpace.mk (range ∘ D.upper)) x.1 y.1,
      AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint φ 0 ∧
      AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ 0 := by
  classical
  by_contra! hno
  exact h (finsum_eq_zero_of_forall_eq_zero fun φ =>
    finsum_eq_if.trans (if_neg fun h' => hno φ h'.1 h'.2))

/-- The differential lowers the Maslov grading by one and keeps the Alexander grading. -/
theorem bothDifferential_mem_supported {R : Type*} [CommRing R] {or : D.Orientations}
    {J : D.StructurePath} (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint z M A) (m s : ℤ) (c : D.Generator →₀ R)
    (hc : c ∈ Finsupp.supported R R {x | M x = m + 1 ∧ A x = s}) :
    bothDifferential R or J z c ∈ Finsupp.supported R R {x | M x = m ∧ A x = s} := by
  intro y hy
  obtain ⟨x, hx, hne⟩ : ∃ x, c x ≠ 0 ∧ bothDifferential R or J z (single x 1) y ≠ 0 := by
    by_contra! hno
    refine mem_support_iff.1 hy ?_
    rw [← Finsupp.sum_single c, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [← smul_single_one, map_smul, Finsupp.smul_apply, hno x (mem_support_iff.1 hx), smul_zero]
  obtain ⟨hxm, hxs⟩ := hc (mem_support_iff.2 hx)
  rw [bothDifferential_single_apply] at hne
  obtain ⟨φ, h₁, h₂⟩ := exists_of_count_ne_zero fun h0 => hne (by rw [h0, Int.cast_zero])
  have hM := h.1 x y φ 1 0 ((h₁.1 1).2 rfl) ((h₁.2 0).2 rfl)
  have hA := h.2 x y φ 0 0 ((h₁.2 0).2 rfl) ((h₂.2 0).2 rfl)
  exact ⟨by omega, by omega⟩

/-- A diagram without circles has one generator. -/
theorem subsingleton_generator (hg : D.genus = 0) : Subsingleton D.Generator := by
  have key : ∀ (d : ℕ) (a b : Fin d → Set D.Surface), d = 0 →
      Subsingleton ↥(torus a ∩ torus b) := by
    rintro _ a b rfl
    exact Grid.subsingleton_torus_inter_zero a b
  exact key _ _ _ (by omega)

/-- **The differential off both basepoints squares to zero** on an admissible diagram, for a generic
path, every system of orientations and every ring. -/
theorem holdsForGenericPath_differential_comp_self (hD : D.IsAdmissible)
    (hz : ∀ j, z ∉ range (D.lower j) ∧ z ∉ range (D.upper j)) :
    D.HoldsForGenericPath fun J => ∀ M A : D.Generator → ℤ,
      IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint z M A →
      ∀ (or : D.Orientations) (R : Type) [CommRing R],
        bothDifferential R or J z ∘ₗ bothDifferential R or J z = 0 := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  rcases Nat.eq_zero_or_pos D.genus with hg | hg
  · have := subsingleton_generator hg
    refine ⟨univ, isOpen_univ, mem_univ _, univ, .univ, dense_univ, fun J _ M A h or R _ => ?_⟩
    suffices h0 : bothDifferential R or J.1 z = 0 by rw [h0, LinearMap.comp_zero]
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    refine (bothDifferential_single_apply or J.1 x y).trans ?_
    by_contra hne
    obtain ⟨φ, h₁, -⟩ := exists_of_count_ne_zero (z := z) (or := or) (J := J.1) fun h0 =>
      hne ((congrArg Int.cast h0).trans Int.cast_zero)
    have := h.1 x y φ 1 0 ((h₁.1 1).2 rfl) ((h₁.2 0).2 rfl)
    rw [Subsingleton.elim x y] at this
    omega
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hDa : (AnalyticBridge.pointed D hd).IsAdmissible := by
    rw [PointedDiagram.isAdmissible_ofComplex_iff, range_const]
    exact hD
  have hsq : (FarFloer.Signs.toBasedData (AnalyticBridge.data D hd)).HoldsForGenericPath fun J =>
      (∀ o : FarFloer.Based.Systems (FarFloer.Signs.toBasedData (AnalyticBridge.data D hd)),
        FarFloer.Based.hatSigned o J ∘ₗ FarFloer.Based.hatSigned o J = 0) ∧
      (FarFloer.Signs.toBasedData (AnalyticBridge.data D hd)).IsPath J :=
    (FarFloer.Based.hasHatSquareZero (D := FarFloer.Signs.toBasedDiagram
      (AnalyticBridge.pointed D hd)) hDa _).and_isPath
  refine AnalyticDiagram.holdsForGenericPath_mono
    (AnalyticBridge.holdsForGenericPath_of_data D hd hsq) fun J ⟨hJ, hpath⟩ M A h or R _ => ?_
  let E := FarFloer.Signs.toBasedDiagram (AnalyticBridge.pointed D hd)
  let e : D.Generator ≃ ↥(univ : Set E.Generator) := (Equiv.Set.univ _).symm
  refine comp_self_eq_zero_of_entries (e := e) (A := A) (hJ or) (bothDifferential_single_apply or J)
    (fun x y hxy => ?_) (fun x y hxy => ?_) fun x y hxy => ?_
  · refine Eq.trans ?_ (FarFloer.Based.hatSigned_single_apply (A := FarFloer.Signs.toBasedData
      (AnalyticBridge.data D hd)) or J (e x) (e y)).symm
    classical
    refine finsum_congr fun φ => finsum_eq_if.trans (if_congr ⟨fun h' => ⟨h'.1.1, fun _ => h'.1.2⟩,
      fun h' => ⟨⟨h'.1, h'.2 0⟩, h'.1, fun n => ?_⟩⟩ rfl rfl)
    obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity (fun k => (hz k).1) (fun k => (hz k).2) φ
    have hm0 := h.2 x y φ 0 m ((h'.2 0 0).2 rfl) hm
    obtain rfl : m = 0 := by omega
    exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique (fun k => (hz k).1)
      (fun k => (hz k).2) hn hm, fun hn => hn ▸ hm⟩
  · by_contra hne
    obtain ⟨φ, h₁, h₂⟩ := exists_of_count_ne_zero hne
    have := h.2 x y φ 0 0 ((h₁.2 0).2 rfl) ((h₂.2 0).2 rfl)
    omega
  · obtain ⟨φ, f, hf, hfw, hnn⟩ := FarFloer.Based.exists_domain_of_hatSigned_ne_zero
      (FarFloer.Signs.toBasedData (AnalyticBridge.data D hd)) hpath or hxy
    have hz' : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun h' =>
      h'.elim (fun h' => let ⟨j, hj⟩ := mem_iUnion.1 h'; (hz j).1 hj) fun h' =>
        let ⟨j, hj⟩ := mem_iUnion.1 h'; (hz j).2 hj
    have hw : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := E.w_notMem 0
    have h₁ := h.2 x y φ (f D.basepoint) (f z) ((hf _ hw _).2 rfl) ((hf _ hz' _).2 rfl)
    have h₂ : f D.basepoint = 0 := hfw _ (mem_range_self (0 : Fin 1))
    have h₃ := hnn z hz'
    omega

/-- **The homology off both basepoints** of an admissible diagram, for a generic path and
coefficients in a Noetherian domain, is finitely generated, and its Euler characteristic is the
signed count of the generators. -/
theorem holdsForGenericPath_piece (hD : D.IsAdmissible)
    (hz : ∀ j, z ∉ range (D.lower j) ∧ z ∉ range (D.upper j)) :
    D.HoldsForGenericPath fun J => ∀ M A : D.Generator → ℤ,
      IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint z M A →
      ∀ (or : D.Orientations) (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R],
        (∀ m s, Module.Finite R (IsHatHomology.piece (bothDifferential R or J z) M A m s)) ∧
        {p : ℤ × ℤ | Nontrivial
          (IsHatHomology.piece (bothDifferential R or J z) M A p.1 p.2)}.Finite ∧
        Module.gradedEulerChar R
            (fun m s : ℤ => IsHatHomology.piece (bothDifferential R or J z) M A m s) =
          IsKnotFilteredComplex.eulerSum M A := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  refine AnalyticDiagram.holdsForGenericPath_mono (holdsForGenericPath_differential_comp_self hD hz)
    fun J hJ M A h or R _ _ _ => ⟨fun m s => ?_, ?_, ?_⟩
  · have h₁ : IsNoetherian R ↥(LinearMap.ker (bothDifferential R or J z) ⊓
        Finsupp.supported R R {x | M x = m ∧ A x = s}) := inferInstance
    exact Module.Finite.quotient R _
  · refine (finite_range fun x => (M x, A x)).subset fun p hp => ?_
    by_contra hno
    refine not_subsingleton_iff_nontrivial.2 hp
      (KnotFloer.subsingleton_cyclesModBoundaries fun c hc _ => ⟨0, zero_mem _, ?_⟩)
    rw [map_zero]
    refine (Finsupp.ext fun x => ?_).symm
    by_contra hx
    exact hno ⟨x, Prod.ext (hc (mem_support_iff.2 hx)).1 (hc (mem_support_iff.2 hx)).2⟩
  · exact KnotFloer.gradedEulerChar_cyclesModBoundaries (hJ M A h or R)
      (bothDifferential_mem_supported h)

end FurtherNotions.LinkKnotFloer

end
