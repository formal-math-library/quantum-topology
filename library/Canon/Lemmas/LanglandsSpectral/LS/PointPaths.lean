import Canon.Lemmas.LanglandsSpectral.LS.PointTests

/-!
# Maps of semifree algebras to square-zero extensions at a point

A map of a semifree algebra to `K ⊕ V[1]` over a point is the test of a derivation of degree one.
Two maps whose derivations differ by a null one are the ends of a path, and along a map of
algebras related classes give derivations that differ by a null one.

## Main results

* `LanglandsSpectral.isDerivationInto_sndPart`: the derivation of a map;
* `LanglandsSpectral.exists_pathHom_of_null`: null differences give paths;
* `LanglandsSpectral.exists_null_of_isRelatedClass`: related classes.
-/

universe u

open CategoryTheory TrivSqZeroExt CommDGAlgCat DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.DGModule DerivedGeometry.FreeGenerators

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (G : FreeGenerators R)
  {K : Type u} [CommRing K] [Algebra k K] (ev : R.zeroHomology →ₐ[k] K)
  {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V]

/-- The part in `V` of a map to `K ⊕ V[1]`. -/
def sndPart (F : R ⟶ squareZeroShift k K V 1) : R.obj.carrier →ₗ[k] V :=
  ((TrivSqZeroExt.sndHom K V).restrictScalars k).comp F.hom.toAlgHom.toLinearMap

omit [Algebra ℚ k] in
/-- The part in `V` vanishes on boundaries. -/
theorem sndPart_d (F : R ⟶ squareZeroShift k K V 1) (a : R.obj.carrier) :
    sndPart F (R.obj.d a) = 0 :=
  congrArg TrivSqZeroExt.snd (F.hom.map_d a)

omit [Algebra ℚ k] in
/-- The part in `V` of a map over the point is a derivation of degree one. -/
theorem isDerivationInto_sndPart {F : R ⟶ squareZeroShift k K V 1}
    (hF : ∀ a, TrivSqZeroExt.fst (F.hom.toAlgHom a) = G.pointEval ev a) :
    IsDerivationInto (fromGround R) (G.pointEval ev) (sndPart F) 1 := by
  refine ⟨fun m hm a ha => (F.hom.map_mem ha).2 hm, fun r => ?_, fun a b => ?_⟩
  · obtain ⟨c, rfl⟩ : ∃ c : k, algebraMap k (groundAlgebra k).obj.carrier c = r := ⟨r, rfl⟩
    rw [AlgHom.commutes]
    exact (congrArg TrivSqZeroExt.snd (F.hom.toAlgHom.commutes c)).trans
      (TrivSqZeroExt.snd_inl V _)
  · show TrivSqZeroExt.snd (F.hom.toAlgHom (a * b)) = _
    rw [map_mul]
    refine (TrivSqZeroExt.snd_mul _ _).trans ?_
    rw [hF, hF, op_smul_eq_smul]
    rfl

omit [Algebra ℚ k] in
/-- A map over the point is determined by its part in `V`. -/
theorem eq_inl_add_inr_sndPart {F : R ⟶ squareZeroShift k K V 1}
    (hF : ∀ a, TrivSqZeroExt.fst (F.hom.toAlgHom a) = G.pointEval ev a) (a : R.obj.carrier) :
    F.hom.toAlgHom a = (inl (G.pointEval ev a) + inr (sndPart F a) : TrivSqZeroExt K V) :=
  (inl_fst_add_inr_snd_eq _).symm.trans (by rw [hF]; rfl)

omit [Algebra ℚ k] in
/-- **A null difference gives a path.** -/
theorem exists_pathHom_of_null {F₀ F₁ : R ⟶ squareZeroShift k K V 1}
    (h₀ : ∀ a, TrivSqZeroExt.fst (F₀.hom.toAlgHom a) = G.pointEval ev a)
    (h₁ : ∀ a, TrivSqZeroExt.fst (F₁.hom.toAlgHom a) = G.pointEval ev a)
    {h : R.obj.carrier →ₗ[k] V} (hh : IsDerivationInto (fromGround R) (G.pointEval ev) h 0)
    (he : ∀ a, sndPart F₁ a = sndPart F₀ a + h (R.obj.d a)) :
    ∃ H : R ⟶ PathForms.obj (squareZeroShift k K V 1),
      H ≫ PathForms.eval _ 0 = F₀ ∧ H ≫ PathForms.eval _ 1 = F₁ := by
  let Y := squareZeroShift k K V 1
  let P := (PathForms.obj Y).obj
  let c := (PathForms.const Y).hom.toAlgHom
  have hinl : ∀ t : K, (inl t : TrivSqZeroExt K V) ∈ Y.obj.deg 0 :=
    fun t => ⟨fun h => absurd rfl h, fun _ => snd_inl V t⟩
  have hinr : ∀ m : V, (inr m : TrivSqZeroExt K V) ∈ Y.obj.deg 1 :=
    fun m => ⟨fun _ => fst_inr K m, fun h => absurd rfl h⟩
  have hcm : ∀ x y : TrivSqZeroExt K V, c (x * y : TrivSqZeroExt K V) = c x * c y :=
    fun x y => map_mul (PathForms.const Y).hom.toAlgHom x y
  have hc0 : c (0 : TrivSqZeroExt K V) = 0 := map_zero (PathForms.const Y).hom.toAlgHom
  have hdc : ∀ y : TrivSqZeroExt K V, P.d (c y) = 0 := fun y =>
    ((PathForms.const Y).hom.map_d y).symm.trans hc0
  have hevc : ∀ (e : Fin 2) (y : TrivSqZeroExt K V),
      (PathForms.eval Y e).hom.toAlgHom (c y) = y := fun e y => PathForms.eval_const (S := Y) e y
  -- the part of the path in the ideal of `V`
  let J : V →ₗ[k] P.carrier :=
    c.toLinearMap.comp ((TrivSqZeroExt.inrHom K V).restrictScalars k :)
  let N : R.obj.carrier →ₗ[k] P.carrier :=
    J.comp (sndPart F₀) + (LinearMap.mulRight k (PathForms.coord Y)).comp (J.comp (h.comp R.obj.d))
      - (LinearMap.mulRight k (PathForms.tau Y)).comp (J.comp h)
  have hN : ∀ a, N a = c (inr (sndPart F₀ a) : TrivSqZeroExt K V) +
      c (inr (h (R.obj.d a)) : TrivSqZeroExt K V) * PathForms.coord Y -
        c (inr (h a) : TrivSqZeroExt K V) * PathForms.tau Y := fun _ => rfl
  have hcomm : ∀ (t : K) (y : P.carrier), y * c (inl t : TrivSqZeroExt K V) =
      c (inl t : TrivSqZeroExt K V) * y := fun t y => by
    have ht : c (inl t : TrivSqZeroExt K V) ∈ P.deg 0 :=
      (PathForms.const Y).hom.map_mem (hinl t)
    induction y using DirectSum.Decomposition.inductionOn P.deg with
    | zero => rw [zero_mul, mul_zero]
    | add a b ha hb => rw [add_mul, mul_add, ha, hb]
    | @homogeneous l a => simpa using (PathForms.obj Y).property a.2 ht
  have hVV : ∀ m m' : V, c (inr m : TrivSqZeroExt K V) * c (inr m' : TrivSqZeroExt K V) = 0 :=
    fun m m' => by rw [← hcm, inr_mul_inr, hc0]
  have hsq : ∀ (m m' : V) (y z : P.carrier), c (inr m : TrivSqZeroExt K V) * y *
      (c (inr m' : TrivSqZeroExt K V) * z) = 0 := fun m m' y z => by
    induction y using DirectSum.Decomposition.inductionOn P.deg with
    | zero => rw [mul_zero, zero_mul]
    | add a b ha hb => rw [mul_add, add_mul, ha, hb, add_zero]
    | @homogeneous l a =>
      rw [mul_assoc, ← mul_assoc (a : P.carrier),
        (PathForms.obj Y).property a.2 ((PathForms.const Y).hom.map_mem (hinr m')), smul_mul_assoc,
        mul_smul_comm, mul_assoc, ← mul_assoc, hVV, zero_mul, smul_zero]
  have hNN : ∀ a b, N a * N b = 0 := fun a b => by
    have h1 : ∀ m m' (y : P.carrier), c (inr m : TrivSqZeroExt K V) *
        (c (inr m' : TrivSqZeroExt K V) * y) = 0 := fun m m' y => by
      rw [← mul_assoc, hVV, zero_mul]
    have h2 : ∀ m m' (y : P.carrier), c (inr m : TrivSqZeroExt K V) * y *
        c (inr m' : TrivSqZeroExt K V) = 0 := fun m m' y => by
      simpa using hsq m m' y 1
    simp only [hN, add_mul, mul_add, sub_mul, mul_sub, hsq, h1, h2, hVV, sub_zero, add_zero]
  have hmod : ∀ (t : K) (m : V), c (inr (t • m) : TrivSqZeroExt K V) =
      c (inl t : TrivSqZeroExt K V) * c (inr m : TrivSqZeroExt K V) := fun t m => by
    rw [← hcm, inl_mul_inr]
  have hJadd : ∀ m m' : V, c (inr (m + m') : TrivSqZeroExt K V) =
      c (inr m : TrivSqZeroExt K V) + c (inr m' : TrivSqZeroExt K V) := fun m m' => map_add J m m'
  have hD₁ := isDerivationInto_sndPart G ev h₁
  have hD₀ := isDerivationInto_sndPart G ev h₀
  have hNmul : ∀ a b, N (a * b) = c (inl (G.pointEval ev a) : TrivSqZeroExt K V) * N b +
      c (inl (G.pointEval ev b) : TrivSqZeroExt K V) * N a := fun a b => by
    have hd : h (R.obj.d (a * b)) =
        G.pointEval ev a • h (R.obj.d b) + G.pointEval ev b • h (R.obj.d a) := by
      have e := he (a * b)
      rw [hD₁.leibniz, hD₀.leibniz, he a, he b, smul_add, smul_add] at e
      exact add_left_cancel (e.symm.trans (by abel))
    simp only [hN, hD₀.leibniz, hh.leibniz, hd, hJadd, hmod, add_mul, mul_add, mul_sub, mul_assoc]
    abel
  let f : R.obj.carrier →ₗ[k] P.carrier :=
    c.toLinearMap.comp ((inlAlgHom k K V).comp (G.pointEval ev)).toLinearMap + N
  have hf : ∀ a, f a = c (inl (G.pointEval ev a) : TrivSqZeroExt K V) + N a := fun _ => rfl
  have hinr0 : c (inr (0 : V) : TrivSqZeroExt K V) = 0 := map_zero J
  have hN1 : N 1 = 0 := by
    rw [hN, DGAlgCat.d_unit, map_zero, hinr0, show sndPart F₀ 1 = 0 from
      (congrArg TrivSqZeroExt.snd (map_one F₀.hom.toAlgHom)).trans TrivSqZeroExt.snd_one, hinr0]
    have e := hh.leibniz 1 1
    rw [one_mul, map_one (G.pointEval ev), one_smul] at e
    rw [left_eq_add.1 e, hinr0, zero_mul, zero_mul, add_zero, sub_zero]
  let H : R ⟶ PathForms.obj Y := ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap f
        (by
          rw [hf, hN1, map_one (G.pointEval ev), inl_one, add_zero]
          exact map_one (PathForms.const Y).hom.toAlgHom)
        (fun a b => by
          rw [hf, hf, hf, hNmul, map_mul (G.pointEval ev), inl_mul, hcm, add_mul, mul_add, mul_add,
            hNN, hcomm (G.pointEval ev b) (N a)]
          abel)
      map_mem := fun {m a} ha => by
        show f a ∈ P.deg m
        rw [hf, hN]
        refine add_mem ?_ (sub_mem (add_mem ?_ ?_) ?_)
        · rcases eq_or_ne m 0 with rfl | hm
          · exact (PathForms.const Y).hom.map_mem (hinl _)
          · rw [show G.pointEval ev a = 0 from (congrArg ev (G.classZero_of_ne hm ha)).trans
              (map_zero ev), inl_zero, hc0]
            exact zero_mem _
        · rcases eq_or_ne m 1 with rfl | hm
          · exact (PathForms.const Y).hom.map_mem (hinr _)
          · rw [hD₀.eq_zero_of_ne m hm a ha, hinr0]
            exact zero_mem _
        · rcases eq_or_ne m 1 with rfl | hm
          · simpa using SetLike.mul_mem_graded ((PathForms.const Y).hom.map_mem (hinr _))
              (PathForms.coord_mem (S := Y))
          · rw [hh.eq_zero_of_ne (m - 1) (by omega) _ (R.obj.d_mem ha), hinr0, zero_mul]
            exact zero_mem _
        · rcases eq_or_ne m 0 with rfl | hm
          · simpa using SetLike.mul_mem_graded ((PathForms.const Y).hom.map_mem (hinr _))
              (PathForms.tau_mem (S := Y))
          · rw [hh.eq_zero_of_ne m hm a ha, hinr0, zero_mul]
            exact zero_mem _
      map_d := fun a => by
        show f (R.obj.d a) = P.d (f a)
        rw [hf, hf, hN, hN, sndPart_d, R.obj.d_d, map_zero, hinr0, zero_mul, map_add, map_sub,
          map_add, show G.pointEval ev (R.obj.d a) = 0 from
            (congrArg ev (G.classZero_d a)).trans (map_zero ev), inl_zero, hc0, hdc, hdc,
          P.d_mul _ ((PathForms.const Y).hom.map_mem (hinr _)),
          P.d_mul _ ((PathForms.const Y).hom.map_mem (hinr _)), hdc, hdc, PathForms.d_coord,
          PathForms.d_tau]
        simp
        rfl }
  refine ⟨H, ?_, ?_⟩
  all_goals
    refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => ?_))
    show (PathForms.eval Y _).hom.toAlgHom (f a) = _
    rw [hf, hN, map_add, map_sub, map_add, map_mul, map_mul, PathForms.eval_coord,
      PathForms.eval_tau, mul_zero, sub_zero]
  · rw [if_neg (by decide), mul_zero, add_zero, hevc, hevc]
    exact (eq_inl_add_inr_sndPart G ev h₀ a).symm
  · rw [if_pos rfl, mul_one, hevc, hevc, hevc, eq_inl_add_inr_sndPart G ev h₁ a, he a]
    exact congrArg (fun t : TrivSqZeroExt K V => inl (G.pointEval ev a) + t)
      (inr_add (R := K) _ _).symm

variable {B : CommDGAlgCat.{u} k} (GB : FreeGenerators B) (evB : B.zeroHomology →ₐ[k] K)

omit [Module Kᵐᵒᵖ V] [IsCentralScalar K V] in
/-- The value of a cycle of a class at an element through the linear part. -/
theorem pointValue_eq_linearCombination
    (g : homCycles (differentials R) (DGModule.self R.obj) (-1)) (a : R.obj.carrier) :
    G.pointValue ev g a =
      ev (Finsupp.linearCombination R.zeroHomology (classValue G G g.1) (G.linearPart a)) := by
  rw [pointValue_apply, G.classZero_derivation]
  simp only [derivationOfCycle_apply]
  rfl

omit [Module Kᵐᵒᵖ V] [IsCentralScalar K V] in
/-- **Related classes give derivations with null difference.** -/
theorem exists_null_of_isRelatedClass [Fact (IsSemifree B)] [Fact (IsSemifree R)]
    (hexact : Amplitude.IsExactAfterTensor G)
    (hcontract : ∀ d, ∃ h : G.linearPiece (d + 1) →ₗ[R.zeroHomology] G.linearPiece (d + 2),
      ∀ z, G.linearDiff (d + 1) (h (G.linearDiff (d + 1) z)) = G.linearDiff (d + 1) z)
    (φ : R ⟶ B) (hev : ∀ c, ev c = evB (mapZeroHomology φ c)) {ι : Type*} [Fintype ι]
    (f : ι → homCycles (differentials R) (DGModule.self R.obj) (-1))
    (f' : ι → homCycles (differentials B) (DGModule.self B.obj) (-1))
    (hrel : ∀ r, IsRelatedClass φ (homClass (f r)) (homClass (f' r))) (v : ι → V) :
    ∃ h : R.obj.carrier →ₗ[k] V, IsDerivationInto (fromGround R) (G.pointEval ev) h 0 ∧
      ∀ a, G.combinedValue ev f v a =
        GB.combinedValue evB f' v (φ.hom.toAlgHom a) + h (R.obj.d a) := by
  choose ψ hψ using fun r => (isRelatedClass_iff G GB hexact hcontract φ (f r) (f' r)).1 (hrel r)
  let u : G.Index → V := fun i => if G.degree i = 0 then ∑ r, evB (ψ r i) • v r else 0
  have hu : ∀ i, (G.degree i : ℤ) ≠ 0 → u i = 0 := fun i hi => if_neg (by omega)
  refine ⟨pointDerivation G ev u, isDerivationInto_pointDerivation G ev hu, fun a => ?_⟩
  have hε : ∀ b, GB.pointEval evB (φ.hom.toAlgHom b) = G.pointEval ev b := fun b => by
    show evB (GB.classZero (φ.hom.toAlgHom b)) = ev (G.classZero b)
    rw [classZero_map GB G, hev]
  have hA := G.isDerivationInto_combinedValue ev f v
  have hB := GB.isDerivationInto_combinedValue evB f' v
  rw [← sub_eq_iff_eq_add']
  refine eq_pointDerivation_d G ev
    (D := G.combinedValue ev f v - (GB.combinedValue evB f' v).comp φ.hom.toAlgHom.toLinearMap)
    ⟨fun l hl y hy => ?_, fun r => ?_, fun p q => ?_⟩ hu (fun i hi => ?_) a
  · show G.combinedValue ev f v y - GB.combinedValue evB f' v (φ.hom.toAlgHom y) = 0
    rw [hA.eq_zero_of_ne l hl y hy, hB.eq_zero_of_ne l hl _ (φ.hom.map_mem hy), sub_zero]
  · show G.combinedValue ev f v _ - GB.combinedValue evB f' v (φ.hom.toAlgHom _) = 0
    obtain ⟨c, rfl⟩ : ∃ c : k, algebraMap k (groundAlgebra k).obj.carrier c = r := ⟨r, rfl⟩
    rw [hA.map_image, AlgHom.commutes, AlgHom.commutes]
    have := hB.map_image (algebraMap k _ c)
    rw [AlgHom.commutes] at this
    rw [this, sub_zero]
  · show G.combinedValue ev f v (p * q) - GB.combinedValue evB f' v (φ.hom.toAlgHom (p * q)) =
      G.pointEval ev p • (G.combinedValue ev f v q - GB.combinedValue evB f' v _) +
        G.pointEval ev q • (G.combinedValue ev f v p - GB.combinedValue evB f' v _)
    rw [hA.leibniz, map_mul, hB.leibniz, hε, hε, smul_sub, smul_sub]
    abel
  · have hev' : ∀ (χ : G.Index → B.zeroHomology) (z : G.LinearModule),
        evB (evalValues G φ χ z) = pointCombination G ev (fun j => evB (χ j)) z := fun χ z => by
      induction z using Finsupp.induction_linear with
      | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
      | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
      | single j c =>
        rw [evalValues_single, pointCombination_single, map_mul, ← hev, smul_eq_mul]
    show G.combinedValue ev f v _ - GB.combinedValue evB f' v (φ.hom.toAlgHom _) = _
    rw [combinedValue_apply, combinedValue_apply, ← Finset.sum_sub_distrib]
    have hterm : ∀ r, G.pointValue ev (f r) (G.gen i) • v r -
        GB.pointValue evB (f' r) (φ.hom.toAlgHom (G.gen i)) • v r =
          pointCombination G ev (fun j => evB (ψ r j) • v r)
            (G.linearPart (R.obj.d (G.gen i))) := fun r => by
      rw [← sub_smul, pointValue_gen, pointValue_eq_linearCombination, hev, ← map_sub,
        hψ r i hi, hev']
      induction G.linearPart (R.obj.d (G.gen i)) using Finsupp.induction_linear with
      | zero => rw [LinearMap.map_zero, LinearMap.map_zero, zero_smul]
      | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, add_smul, hp, hq]
      | single j c => rw [pointCombination_single, pointCombination_single, smul_eq_mul, mul_smul]
    rw [Finset.sum_congr rfl fun r _ => hterm r]
    have hz : ∀ j, G.linearPart (R.obj.d (G.gen i)) j ≠ 0 → G.degree j = 0 := fun j hj =>
      by_contra fun h0 =>
        hj (G.linearPart_apply_eq_zero (R.obj.d_mem (G.gen_mem i)) (by omega))
    revert hz
    generalize G.linearPart (R.obj.d (G.gen i)) = z
    intro hz
    rw [← z.sum_single]
    simp only [map_finsuppSum]
    simp only [Finsupp.sum, pointCombination_single]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show u j = ∑ r, evB (ψ r j) • v r from if_pos (hz j (Finsupp.mem_support_iff.1 hj)),
      Finset.smul_sum]

end LanglandsSpectral

end
