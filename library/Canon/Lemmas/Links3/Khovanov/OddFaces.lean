import Canon.Khovanov.Odd.SignAssignment

/-!
# Anticommuting signs over every ring

Signs that make the square faces of the odd Khovanov cube anticommute over the integers make them
anticommute over every commutative ring: the ring map `ℤ → R` gives maps of the exterior algebras on
the circles that pass the edge maps, and their images span.

* `Published3.OddKhovanov.baseChange R s`: the map of the exterior algebras.
* `Published3.OddKhovanov.edgeHom_add_edgeHom`: anticommutation over every ring.
-/

noncomputable section

namespace Published3.OddKhovanov

open Diagram _root_.OddKhovanov

universe u

variable (R : Type u) [CommRing R] {D : PD}

/-- The map of the exterior algebras on the circles of a state that the ring map `ℤ → R` induces. -/
def baseChange (s : D.State) : CircleExterior ℤ D s →ₐ[ℤ] CircleExterior R D s :=
  ExteriorAlgebra.lift ℤ ⟨((ExteriorAlgebra.ι R).toAddMonoidHom.comp
    (Finsupp.mapRange.addMonoidHom (Int.castAddHom R))).toIntLinearMap,
    fun _ => ExteriorAlgebra.ι_sq_zero _⟩

/-- The change of coefficients on a vector. -/
theorem baseChange_ι (s : D.State) (v : D.Circle s →₀ ℤ) :
    baseChange R s (ExteriorAlgebra.ι ℤ v) =
      ExteriorAlgebra.ι R (v.mapRange (Int.cast : ℤ → R) Int.cast_zero) :=
  (CliffordAlgebra.lift_ι_apply _ _ _).trans rfl

/-- The change of coefficients on a circle. -/
theorem baseChange_ι_single (s : D.State) (C : D.Circle s) :
    baseChange R s (ExteriorAlgebra.ι ℤ (Finsupp.single C 1)) =
      ExteriorAlgebra.ι R (Finsupp.single C 1) := by
  rw [baseChange_ι, Finsupp.mapRange_single, Int.cast_one]

/-- The change of coefficients passes the maps that a map of circles induces. -/
theorem baseChange_transferHom (s t : D.State) (x : CircleExterior ℤ D s) :
    baseChange R t (transferHom ℤ D s t x) = transferHom R D s t (baseChange R s x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    rw [map_mul, map_mul, map_mul, map_mul, hx]
    congr 1
    change baseChange R t (transferHom ℤ D s t (ExteriorAlgebra.ι ℤ v)) =
      transferHom R D s t (baseChange R s (ExteriorAlgebra.ι ℤ v))
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single C n =>
      rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul,
        map_zsmul, map_zsmul, baseChange_ι_single]
      simp only [transferHom, ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, baseChange_ι_single]

/-- The change of coefficients passes the edge maps. -/
theorem baseChange_edgeMap (a : Arrows D) (e : Edge D) (x : CircleExterior ℤ D e.source) :
    baseChange R e.target (edgeMap ℤ a e x) = edgeMap R a e (baseChange R e.source x) := by
  unfold edgeMap
  split_ifs
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, map_mul,
      baseChange_transferHom, splitDifference, circleGen, map_sub, baseChange_ι_single]
  · exact baseChange_transferHom R _ _ x

/-- The exterior algebra over `R` is spanned by the image of the one over `ℤ`. -/
theorem mem_span_range_baseChange (s : D.State) (x : CircleExterior R D s) :
    x ∈ Submodule.span R (Set.range (baseChange R s)) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, map_one _⟩)
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | ι_mul x v hx =>
    change ExteriorAlgebra.ι R v * x ∈ _
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, add_mul]; exact Submodule.add_mem _ hv hw
    | single C r =>
      rw [show Finsupp.single C r = r • Finsupp.single C 1 by simp, map_smul, smul_mul_assoc]
      refine Submodule.smul_mem _ _ ?_
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, rfl⟩ := hy
        exact Submodule.subset_span ⟨ExteriorAlgebra.ι ℤ (Finsupp.single C 1) * z, by
          rw [map_mul, baseChange_ι_single]⟩
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy

/-- The map of the chain groups that the ring map `ℤ → R` induces. -/
def chainBaseChange (D : PD) : ChainGroup ℤ D →ₗ[ℤ] ChainGroup R D :=
  LinearMap.pi fun s => (baseChange R s).toLinearMap ∘ₗ LinearMap.proj s

/-- The change of coefficients passes the edges as endomorphisms of the chain group. -/
theorem chainBaseChange_edgeHom (a : Arrows D) (e : Edge D) (x : ChainGroup ℤ D) :
    chainBaseChange R D (edgeHom ℤ a e x) = edgeHom R a e (chainBaseChange R D x) := by
  funext t
  change baseChange R t (Pi.single e.target (edgeMap ℤ a e (x e.source)) t) =
    (Pi.single e.target (edgeMap R a e (baseChange R e.source (x e.source))) : ChainGroup R D) t
  rcases eq_or_ne t e.target with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same, baseChange_edgeMap]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

variable {R}

/-- The map of an edge sees only the component at its source. -/
theorem edgeHom_single (a : Arrows D) (e : Edge D) (x : ChainGroup R D) :
    edgeHom R a e (Pi.single e.source (x e.source)) = edgeHom R a e x := by
  change LinearMap.single R (CircleExterior R D) e.target
    (edgeMap R a e ((Pi.single e.source (x e.source) : ChainGroup R D) e.source)) = _
  rw [Pi.single_eq_same]
  rfl

/-- **Signs that make the faces anticommute over `ℤ` do so over every ring.** -/
theorem signed_path_add_signed_path' {a : Arrows D} {ε : Edge D → ℤˣ} (h : IsAnticommuting a ε)
    (f : Face D) : (((ε f.edge₁ * ε f.edge₂ : ℤˣ) : ℤ) : R) • f.path R a +
      (((ε f.edge₃ * ε f.edge₄ : ℤˣ) : ℤ) : R) • f.path' R a = 0 := by
  refine LinearMap.ext fun x => ?_
  have hx : f.path R a x = f.path R a (Pi.single f.source (x f.source)) ∧
      f.path' R a x = f.path' R a (Pi.single f.source (x f.source)) :=
    ⟨congrArg (edgeHom R a f.edge₂) (edgeHom_single a f.edge₁ x).symm,
      congrArg (edgeHom R a f.edge₄) (edgeHom_single a f.edge₃ x).symm⟩
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hx.1, hx.2,
    LinearMap.zero_apply]
  have hspan := mem_span_range_baseChange R f.source (x f.source)
  clear hx
  generalize x f.source = w at hspan
  induction hspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    have hz : (Pi.single f.source (baseChange R f.source z) : ChainGroup R D) =
        chainBaseChange R D (Pi.single f.source z) := by
      funext t
      rcases eq_or_ne t f.source with rfl | ht
      · exact (Pi.single_eq_same _ _).trans
          (congrArg (baseChange R f.source) (Pi.single_eq_same _ z).symm)
      · exact (Pi.single_eq_of_ne ht _).trans ((map_zero (baseChange R t)).symm.trans
          (congrArg (baseChange R t) (Pi.single_eq_of_ne ht z).symm))
    have h1 := congrArg (chainBaseChange R D) (LinearMap.congr_fun (h f) (Pi.single f.source z))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_zsmul, Face.path,
      Face.path', LinearMap.comp_apply, chainBaseChange_edgeHom, ← hz] at h1
    simpa only [Int.cast_smul_eq_zsmul, LinearMap.zero_apply, map_zero, Face.path, Face.path',
      LinearMap.comp_apply] using h1
  | zero => simp
  | add y z _ _ hy hz =>
    rw [Pi.single_add, map_add, map_add, smul_add, smul_add, add_add_add_comm, hy, hz, add_zero]
  | smul c y _ hy =>
    rw [Pi.single_smul, map_smul, map_smul, smul_comm _ c, smul_comm _ c, ← smul_add, hy]
    exact smul_zero c

/-- The two composites from a state around a square, with signs that make the faces anticommute,
cancel, in any order of the two crossings. -/
theorem edgeHom_add_edgeHom {a : Arrows D} {ε : Edge D → ℤˣ} (h : IsAnticommuting a ε)
    (s : D.State) {c b : D.Crossing} (hc : s c = false) (hb : s b = false)
    (hcb : Function.update s c true b = false) (hbc : Function.update s b true c = false)
    (x : ChainGroup R D) :
    (((ε ⟨(s, c), hc⟩ * ε ⟨(Function.update s c true, b), hcb⟩ : ℤˣ) : ℤ) : R) •
        edgeHom R a ⟨(Function.update s c true, b), hcb⟩ (edgeHom R a ⟨(s, c), hc⟩ x) +
      (((ε ⟨(s, b), hb⟩ * ε ⟨(Function.update s b true, c), hbc⟩ : ℤˣ) : ℤ) : R) •
        edgeHom R a ⟨(Function.update s b true, c), hbc⟩ (edgeHom R a ⟨(s, b), hb⟩ x) = 0 := by
  have hne : c ≠ b := by
    rintro rfl
    simp at hcb
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact LinearMap.congr_fun (signed_path_add_signed_path' h ⟨s, c, b, hlt, hc, hb⟩) x
  · exact (add_comm _ _).trans
      (LinearMap.congr_fun (signed_path_add_signed_path' h ⟨s, b, c, hlt, hb, hc⟩) x)

/-- An edge adds one crossing with the 1-resolution. -/
theorem card_target (e : Edge D) : (Finset.univ.filter fun c => e.target c = true).card =
    (Finset.univ.filter fun c => e.source c = true).card + 1 := by
  have h : (Finset.univ.filter fun c => e.target c = true) =
      insert e.crossing (Finset.univ.filter fun c => e.source c = true) := by
    ext c
    by_cases hc : c = e.1.2 <;> simp [Function.update_apply, hc]
  rw [h, Finset.card_insert_of_notMem (by simpa using e.2)]

end Published3.OddKhovanov
