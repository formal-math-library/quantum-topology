/-
The bottom lines of the two models of `CF⁺` and the complexes at `U = 0`.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.FlipExistence
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereFlip

/-!
# The axes of a knot complex with the homology of the sphere

The part of `C{i ≥ 0}` killed by `U` is the complex at `U = 0`, and that of `C{j ≥ 0}` the one of
the complex with the levels exchanged.  So the normalisation of the knot complex of a diagram of
the sphere, and of the diagram with the basepoints exchanged, gives the sphere classes of the two
towers.

## Main results

* `SurgeryFormula.hasSphereColumn_of_isSphereHomology`, `hasSphereRow_of_isSphereHomology`.
* `SurgeryFormula.hasSphereHomology_iff`: the same for the complex `C{i = 0}`.
* `SurgeryFormula.isCanonicalFlip`, `hasFlipEquivalence`: the flip is canonical, and there is one.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis

namespace KnotFloer.SurgeryFormula

variable {G : Type*} (C : KnotComplex G)

/-- If the region has the basis elements `[x, a]` with `o x ≤ a` and if on the line `a = o x`, whose
elements are indexed by `k`, the differential is `D` and the grading is `M`, then the tower of the
region has a sphere class exactly when `D` has the homology of the sphere. -/
theorem exists_isSphereClass_iff_of_line {R : Set (ℤ × ℤ)} (hR : IsUpperSet R)
    (hbot : ∀ x : G, ∃ a : ℤ, ∀ b ≤ a, (x, b) ∉ regionBasis C.alexander R) (o : G → ℤ)
    (hmem : ∀ x a, (x, a) ∈ regionBasis C.alexander R ↔ o x ≤ a) {I : Type*} (k : I ≃ G)
    {D : (I →₀ ZMod 2) →ₗ[ZMod 2] (I →₀ ZMod 2)}
    (hD : ∀ x y, infinityDifferential C.differential (single (k x, o (k x)) 1) (k y, o (k y)) =
      D (single x 1) y)
    {M : I → ℤ} (hM : ∀ x, infinityGrading C.maslov (k x, o (k x)) = M x) :
    (∃ c, (regionTower C hR hbot).IsSphereClass c) ↔
      IsKnotFilteredComplex.IsSphereHomology D M := by
  classical
  let T := regionTower C hR hbot
  let j : I → regionBasis C.alexander R := fun x => ⟨(k x, o (k x)), (hmem _ _).2 le_rfl⟩
  have hj : Function.Injective j := fun x y e =>
    k.injective (Prod.ext_iff.1 (congrArg Subtype.val e)).1
  let ι : (I →₀ ZMod 2) →ₗ[ZMod 2] (regionBasis C.alexander R →₀ ZMod 2) :=
    lmapDomain (ZMod 2) (ZMod 2) j
  let ρ : (regionBasis C.alexander R →₀ ZMod 2) →ₗ[ZMod 2] (I →₀ ZMod 2) :=
    lcomapDomain j hj
  have hρ : ∀ v x, ρ v x = v (j x) := fun v x => rfl
  have hι : Function.Injective ι := mapDomain_injective hj
  have hUapp : ∀ (v : regionBasis C.alexander R →₀ ZMod 2) (x : G) (a : ℤ)
      (ha : (x, a) ∈ regionBasis C.alexander R) (ha' : (x, a + 1) ∈ regionBasis C.alexander R),
      T.U v ⟨(x, a), ha⟩ = v ⟨(x, a + 1), ha'⟩ := by
    intro v x a ha ha'
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, Finsupp.add_apply, hu, hw]
    | single p c =>
      rw [← smul_single_one p c, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
      refine congrArg (c • ·) ?_
      show projection (infinityShift G 1) _ _ (single p 1) ⟨(x, a), ha⟩ = _
      rw [projection_apply_single]
      simp only [infinityShift, lmapDomain_apply, mapDomain_single, Finsupp.single_apply,
        Subtype.ext_iff, Prod.ext_iff]
      refine if_congr ?_ rfl rfl
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by omega⟩
  have hιU : ∀ u, T.U (ι u) = 0 := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw, add_zero]
    | single x c =>
      simp only [ι, lmapDomain_apply, mapDomain_single]
      rw [← smul_single_one (j x) c, map_smul]
      refine smul_eq_zero_of_right _ (projection_shift_single_eq_zero 1 _ _ _ fun h' => ?_)
      have : o (k x) ≤ o (k x) - 1 := (hmem _ _).1 h'
      omega
  have hker : ∀ v, T.U v = 0 → v = ι (ρ v) := fun v hv => Finsupp.ext fun ⟨⟨x, a⟩, ha⟩ => by
    obtain ⟨x, rfl⟩ := k.surjective x
    rcases eq_or_lt_of_le ((hmem (k x) a).1 ha) with rfl | hlt
    · show v (j x) = mapDomain j (ρ v) (j x)
      rw [mapDomain_apply hj, hρ]
    · have h₁ : (k x, a - 1) ∈ regionBasis C.alexander R := (hmem _ _).2 (by omega)
      have := hUapp v (k x) (a - 1) h₁ (by rwa [sub_add_cancel])
      rw [hv, Finsupp.coe_zero, Pi.zero_apply] at this
      simp only [sub_add_cancel] at this
      show v ⟨(k x, a), ha⟩ = mapDomain j (ρ v) ⟨(k x, a), ha⟩
      rw [mapDomain_of_notMem_range, ← this]
      rintro ⟨y, hy⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val hy)
      simp only [j] at h₁ h₂ hlt
      rw [h₁] at h₂
      omega
  have hd : ∀ u, T.d (ι u) = ι (D u) := fun u => by
    rw [hker (T.d (ι u)) (by rw [T.U_d, hιU, map_zero])]
    refine congrArg ι ?_
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => simp only [map_add, hu, hw]
    | single x c =>
      rw [← smul_single_one x c, map_smul, map_smul, map_smul, map_smul]
      refine congrArg (c • ·) (Finsupp.ext fun y => ?_)
      rw [hρ, ← hD]
      simp only [ι, lmapDomain_apply, mapDomain_single]
      exact projection_apply_single _ _ _ _ _
  constructor
  · rintro ⟨c, hc⟩
    have hιc := hker c hc.U_eq
    have hdeg : ∀ x, ρ c x ≠ 0 → M x = 0 := fun x hx =>
      (hM x).symm.trans (@hc.mem_deg (j x) (mem_support_iff.2 hx))
    refine ⟨ρ c, fun x hx => hdeg x (mem_support_iff.1 hx),
      hι (by rw [← hd, ← hιc, hc.d_eq, map_zero]),
      fun ⟨u, hu⟩ => hc.not_boundary _ (hιU u) (by rw [hd, hu, ← hιc]), fun z hz => ?_⟩
    obtain ⟨a, w, hw, e⟩ := hc.span _ (hιU z) (by rw [hd, hz, map_zero])
    have e' : z = a • ρ c + D (ρ w) := hι (by
      rw [map_add, map_smul, ← hιc, ← hd, ← hker w hw]; exact e)
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
    · exact Or.inl ⟨ρ w, by rw [e', zero_smul, zero_add]⟩
    · exact Or.inr ⟨ρ w, by rw [e', one_smul, add_sub_cancel_left]⟩
  rintro ⟨c, hc, hdc, hcn, hall⟩
  refine ⟨ι c, ⟨fun q hq => ?_, hιU c, by rw [hd, hdc, map_zero], fun w hw hwc => ?_,
    fun z hz hdz => ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (mapDomain_support hq)
    exact (hM x).trans (hc hx)
  · rw [hker w hw, hd] at hwc
    exact hcn ⟨_, hι hwc⟩
  · have hDz : D (ρ z) = 0 := hι (by rw [map_zero, ← hd, ← hker z hz, hdz])
    rcases hall _ hDz with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨0, ι u, hιU u, by rw [zero_smul, zero_add, hd, hu, ← hker z hz]⟩
    · exact ⟨1, ι u, hιU u, by
        rw [one_smul, hd, ← map_add, hu, add_sub_cancel, ← hker z hz]⟩

/-- The entries of the differential along the line `a = 0`. -/
theorem infinityDifferential_single_zero_apply
    (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))) (x y : G) :
    infinityDifferential δ (single (x, 0) 1) (y, 0) = constantPart δ (single x 1) y := by
  rw [infinityDifferential_single, constantPart_single]
  have := toInfinity_apply 0 (δ (single x 1)) y 0
  rw [Nat.cast_zero, sub_zero] at this
  rw [this]
  simp [constantTerms, MvPolynomial.constantCoeff_eq]

/-- The entries at `U = 0` of the complex with the levels exchanged are those of the differential
along the line `j = 0`. -/
theorem constantPart_swap_differential_single_apply (x y : G) :
    constantPart C.swap.differential (single x 1) y =
      infinityDifferential C.differential (single (x, -C.alexander x) 1) (y, -C.alexander y) := by
  rw [← infinityDifferential_single_zero_apply]
  have e := LinearMap.congr_fun C.levelShift_comp_infinityDifferential
    (single (x, -C.alexander x) 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, levelShift_single] at e
  simp only [neg_add_cancel] at e
  have e' := Finsupp.ext_iff.1 e (y, 0)
  rw [← e', show ((y, 0) : G × ℤ) =
    (fun p : G × ℤ => (p.1, p.2 + C.alexander p.1)) (y, -C.alexander y) by simp]
  exact mapDomain_apply (fun p q hpq => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hpq
    simp only at h₁ h₂
    exact Prod.ext h₁ (by rw [h₁] at h₂; omega)) _ _

/-- The normalisation of the Maslov grading makes the column a sphere line. -/
theorem hasSphereColumn_of_isSphereHomology
    (h : IsKnotFilteredComplex.IsSphereHomology (constantPart C.differential) C.maslov) :
    HasSphereColumn C :=
  (exists_isSphereClass_iff_of_line C isUpperSet_bRegion _ (fun _ => 0) (fun _ _ => Iff.rfl)
    (Equiv.refl G) (infinityDifferential_single_zero_apply _)
    fun x => by simp [infinityGrading]).2 h

/-- The complex `C{i = 0}` has the homology of the three-sphere exactly when the column is a sphere
line. -/
theorem hasSphereHomology_iff : C.HasSphereHomology 0 ↔ HasSphereColumn C := by
  have h0 (p : (hatComplex C).basis) : p.1 = (p.1.1, 0) := Prod.ext rfl p.2
  exact (exists_isSphereClass_iff_of_line C isUpperSet_bRegion _ (fun _ => 0) (fun _ _ => Iff.rfl)
    (D := (hatComplex C).differential) (M := (hatComplex C).grading)
    ⟨fun p => p.1.1, fun x => ⟨(x, 0), rfl⟩, fun p => Subtype.ext (h0 p).symm, fun _ => rfl⟩
    (fun p q => by rw [projection_apply_single, h0 p, h0 q]; rfl)
    fun p => congrArg (infinityGrading C.maslov) (h0 p).symm).symm

variable {C} in
/-- When the column has the homology of the three-sphere, every chain homotopy equivalence from
`C{j ≥ 0}` to `B⁺` is canonical. -/
theorem isCanonicalFlip (hcol : HasSphereColumn C)
    {e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (he : IsHomotopyEquiv (bComplex' C) (bComplex C) e) :
    FurtherNotions.KnotFloer.IsCanonicalFlip C e := by
  refine ⟨he, fun e' he' => flip_homotopic hcol ?_ he he', 0, (hasSphereHomology_iff C).2 hcol⟩
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨he, f, hf, hef, hfe⟩ := he
  exact ⟨f c, hc.map ⟨LinearMap.congr_fun hf.1, LinearMap.congr_fun hf.2.1, hf.2.2⟩
    (towerMap_of_isGradedChainMap he) hef hfe⟩

variable {C} in
/-- With the homology of the sphere on both axes there is exactly one flip up to homotopy. -/
theorem hasFlipEquivalence (hcol : HasSphereColumn C) (hrow : HasSphereRow C) :
    HasFlipEquivalence C :=
  (exists_flipEquivalence hcol hrow).imp fun _ => isCanonicalFlip hcol

/-- The normalisation of the complex with the levels exchanged makes the row a sphere line. -/
theorem hasSphereRow_of_isSphereHomology
    (h : IsKnotFilteredComplex.IsSphereHomology (constantPart C.swap.differential)
      C.swap.maslov) :
    HasSphereRow C := by
  refine (exists_isSphereClass_iff_of_line C isUpperSet_bRegion' _ (fun x => -C.alexander x)
    (fun x a => ?_) (Equiv.refl G)
    (fun x y => (constantPart_swap_differential_single_apply C x y).symm) fun x => ?_).2 h
  · show (0 : ℤ) ≤ a + C.alexander x ↔ _
    omega
  · rw [← C.infinityGrading_swap]
    simp [infinityGrading]

end KnotFloer.SurgeryFormula
