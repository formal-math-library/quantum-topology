import Canon.Lemmas.DerivedGeometry.SingularSupport.RelatedCombinations
import Canon.Lemmas.LanglandsSpectral.LS.ShiftTests

/-!
# Tests of combinations of classes along a map

When classes of degree two of an algebra combine along a map to a class of the target, then at a
point of the target the test of that class and the test of the combination differ by a null one.

## Main results

* `LanglandsSpectral.exists_null_of_isImageValues`;
* `LanglandsSpectral.exists_pathHom_of_isImageValues`: the tests are the ends of a path.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry DerivedGeometry.DG DerivedGeometry.DGModule
  DerivedGeometry.FreeGenerators

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R B : CommDGAlgCat.{u} k}
  (G : FreeGenerators R) (GB : FreeGenerators B) {K : Type u} [CommRing K] [Algebra k K]
  {ev : R.zeroHomology →ₐ[k] K} (evB : B.zeroHomology →ₐ[k] K)
  {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V]

omit [Module Kᵐᵒᵖ V] [IsCentralScalar K V] in
/-- **Combinations of classes give derivations with null difference.** -/
theorem exists_null_of_isImageValues (φ : R ⟶ B)
    (hev : ∀ c, ev c = evB (mapZeroHomology φ c)) {m : ℕ} (b : Fin m → zeroCycles B)
    (g : Fin m → homCycles (differentials R) (DGModule.self R.obj) (-1))
    (g' : homCycles (differentials B) (DGModule.self B.obj) (-1))
    (hrel : IsImageValues G GB φ (𝟙 B)
      (fun i => ∑ l, B.toZeroHomology (b l) * mapZeroHomology φ (classValue G G (g l).1 i))
      (classValue GB GB g'.1)) (w : V) :
    ∃ h : R.obj.carrier →ₗ[k] V, IsDerivationInto (fromGround R) (G.pointEval ev) h 0 ∧
      ∀ a, G.combinedValue ev g (fun l => evB (B.toZeroHomology (b l)) • w) a =
        GB.combinedValue evB (fun _ : Fin 1 => g') (fun _ => w) (φ.hom.toAlgHom a) +
          h (R.obj.d a) := by
  obtain ⟨ψ, hψ⟩ := hrel
  let u : G.Index → V := fun i => if G.degree i = 0 then evB (ψ i) • w else 0
  have hu : ∀ i, (G.degree i : ℤ) ≠ 0 → u i = 0 := fun i hi => if_neg (by omega)
  refine ⟨pointDerivation G ev u, isDerivationInto_pointDerivation G ev hu, fun a => ?_⟩
  have hε : ∀ c, GB.pointEval evB (φ.hom.toAlgHom c) = G.pointEval ev c := fun c => by
    show evB (GB.classZero (φ.hom.toAlgHom c)) = ev (G.classZero c)
    rw [classZero_map GB G, hev]
  let v : Fin m → V := fun l => evB (B.toZeroHomology (b l)) • w
  have hA := G.isDerivationInto_combinedValue ev g v
  have hB := GB.isDerivationInto_combinedValue evB (fun _ : Fin 1 => g') (fun _ => w)
  rw [← sub_eq_iff_eq_add']
  refine eq_pointDerivation_d G ev
    (D := G.combinedValue ev g v -
      (GB.combinedValue evB (fun _ : Fin 1 => g') (fun _ => w)).comp φ.hom.toAlgHom.toLinearMap)
    ⟨fun l hl y hy => ?_, fun r => ?_, fun p q => ?_⟩ hu (fun i hi => ?_) a
  · show G.combinedValue ev g v y -
      GB.combinedValue evB (fun _ : Fin 1 => g') (fun _ => w) (φ.hom.toAlgHom y) = 0
    rw [hA.eq_zero_of_ne l hl y hy, hB.eq_zero_of_ne l hl _ (φ.hom.map_mem hy), sub_zero]
  · show G.combinedValue ev g v _ -
      GB.combinedValue evB (fun _ : Fin 1 => g') (fun _ => w) (φ.hom.toAlgHom _) = 0
    obtain ⟨c, rfl⟩ : ∃ c : k, algebraMap k (groundAlgebra k).obj.carrier c = r := ⟨r, rfl⟩
    rw [hA.map_image, AlgHom.commutes, AlgHom.commutes]
    have := hB.map_image (algebraMap k _ c)
    rw [AlgHom.commutes] at this
    rw [this, sub_zero]
  · let D' := GB.combinedValue evB (fun _ : Fin 1 => g') (fun _ => w)
    show G.combinedValue ev g v (p * q) - D' (φ.hom.toAlgHom (p * q)) =
      G.pointEval ev p • (G.combinedValue ev g v q - D' (φ.hom.toAlgHom q)) +
        G.pointEval ev q • (G.combinedValue ev g v p - D' (φ.hom.toAlgHom p))
    rw [hA.leibniz, map_mul, hB.leibniz, hε, hε, smul_sub, smul_sub]
    abel
  · have hev' : ∀ (χ : G.Index → B.zeroHomology) (z : G.LinearModule),
        evB (evalValues G φ χ z) = pointCombination G ev (fun j => evB (χ j)) z := fun χ z => by
      induction z using Finsupp.induction_linear with
      | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
      | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
      | single j c =>
        rw [evalValues_single, pointCombination_single, map_mul, ← hev, smul_eq_mul]
    have hi' := hψ i hi
    rw [Category.comp_id] at hi'
    have hi'' : ∑ l, evB (B.toZeroHomology (b l)) * G.pointValue ev (g l) (G.gen i) -
        GB.pointValue evB g' (φ.hom.toAlgHom (G.gen i)) =
          pointCombination G ev (fun j => evB (ψ j)) (G.linearPart (R.obj.d (G.gen i))) := by
      rw [← hev', ← hi', map_sub, map_sum, pointValue_eq_linearCombination, evalValues_id]
      exact congrArg (· - _) (Finset.sum_congr rfl fun l _ => by rw [map_mul, pointValue_gen, hev])
    show G.combinedValue ev g v _ -
      GB.combinedValue evB (fun _ : Fin 1 => g') (fun _ => w) (φ.hom.toAlgHom (G.gen i)) = _
    rw [combinedValue_apply, combinedValue_apply, Fin.sum_univ_one,
      show ∑ l, G.pointValue ev (g l) (G.gen i) • v l =
        (∑ l, evB (B.toZeroHomology (b l)) * G.pointValue ev (g l) (G.gen i)) • w from
        (Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]).trans
          Finset.sum_smul.symm, ← sub_smul, hi'']
    have hz : ∀ j, G.linearPart (R.obj.d (G.gen i)) j ≠ 0 → G.degree j = 0 := fun j hj =>
      by_contra fun h0 =>
        hj (G.linearPart_apply_eq_zero (R.obj.d_mem (G.gen_mem i)) (by omega))
    revert hz
    generalize G.linearPart (R.obj.d (G.gen i)) = z
    intro hz
    rw [← z.sum_single]
    simp only [map_finsuppSum]
    simp only [Finsupp.sum, pointCombination_single, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show u j = evB (ψ j) • w from if_pos (hz j (Finsupp.mem_support_iff.1 hj)), smul_eq_mul,
      mul_smul]

/-- **The test of the class and that of the combination are the ends of a path.** -/
theorem exists_pathHom_of_isImageValues {K : CommAlgCat.{u} k}
    {ev : R.zeroHomology →ₐ[k] K} (evB : B.zeroHomology →ₐ[k] K) {V : Type u} [AddCommGroup V]
    [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V]
    (φ : R ⟶ B) (hev : ev = evB.comp (zeroHomologyMap φ)) {m : ℕ} (b : Fin m → zeroCycles B)
    (g : Fin m → homCycles (differentials R) (DGModule.self R.obj) (-1))
    (g' : homCycles (differentials B) (DGModule.self B.obj) (-1))
    (hrel : IsImageValues G GB φ (𝟙 B)
      (fun i => ∑ l, B.toZeroHomology (b l) * mapZeroHomology φ (classValue G G (g l).1 i))
      (classValue GB GB g'.1)) (w : V) :
    ∃ H : R ⟶ PathForms.obj (squareZeroShift k K V 1),
      H ≫ PathForms.eval _ 0 = φ ≫ GB.shiftMap evB (fun _ : Fin 1 => g') (fun _ => w) ∧
        H ≫ PathForms.eval _ 1 =
          G.shiftMap ev g fun l => evB (B.toZeroHomology (b l)) • w := by
  obtain ⟨h, hh, he⟩ := exists_null_of_isImageValues G GB evB φ (fun c => (congrArg
    (fun f : R.zeroHomology →ₐ[k] K => f c) hev).trans
      (congrArg evB (congrFun (congrArg DFunLike.coe (mapZeroHomology_eq_zeroHomologyMap φ))
          c).symm))
    b g g' hrel w
  refine exists_pathHom_of_null G ev (fun a => ?_) (fst_shiftMap G ev g _) hh fun a => ?_
  · exact (fst_shiftMap GB evB (fun _ : Fin 1 => g') (fun _ => w) (φ.hom.toAlgHom a)).trans
      (pointEval_map G ev GB φ hev a)
  · rw [sndPart_shiftMap, he]
    exact congrArg (· + h (R.obj.d a)) (sndPart_shiftMap GB evB (fun _ : Fin 1 => g') (fun _ => w)
      (φ.hom.toAlgHom a)).symm

end LanglandsSpectral

end
