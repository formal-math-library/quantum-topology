import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.FurtherNotions.LevinWen.NetCoord
import Canon.Lemmas.FurtherTheory.SplitEdgeSite.Words

/-!
# The plaquette operators of a circle

A link with both ends at one vertex of the sphere is the boundary of two plaquettes. In every
unitary fusion category the matrix elements of the two plaquette operators are, up to phases that
come from the choice of unit vectors at the vertex, the products of the dimensions of the two labels
divided by the sum of the squares of all dimensions.

## Main results

* `FurtherNotions.LevinWen.norm_plaquetteColumn_circle`: the moduli of the matrix elements.
-/

universe v u

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet FurtherTheory.StringNet
  CombinatorialMapB
open scoped Classical ComplexConjugate

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
  {o : Orientation loopSphere.dual} {first : {a : Fin 1 → Fin 2 // ∀ v, loopSphere.vert (a v) = v}}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The sum of the squares of the dimensions is positive. -/
theorem finsum_sq_re_scalarDim_pos :
    0 < ∑ᶠ i : SimpleClass C, (PivotalCategoryB.scalarDim ℂ i.out).re ^ 2 := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have hd := scalarDim_re_pos (C := C) IsUnitarySphericalFusion.isUnitaryPivotal
  exact finsum_pos (fun i => sq_nonneg _) ⟨SimpleClass.unit ℂ C, pow_pos (hd _) 2⟩ (Set.toFinite _)

/-- A loop merged into the link without a label gives the link the colour of the loop or its
dual. -/
theorem exists_equiv_loopColour_circle (p : Fin 2) : ∃ σ : SimpleClass C ≃ SimpleClass C, ∀ i,
    Nonempty (loopColour o (loopAt p i.out) (fun _ : Fin 1 => (SimpleClass.unit ℂ C).out) 0 ≅
      (σ i).out) ∧
    PivotalCategoryB.scalarDim ℂ (σ i).out = PivotalCategoryB.scalarDim ℂ i.out := by
  obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  let x := posDart loopSphere.dual o 0
  have hx : loopSphere.dual.vert x ≠
      loopSphere.dual.vert ((loopSphere.dual.rot⁻¹ * loopSphere.dual.flip) x) := by
    generalize x = y
    revert y
    decide
  have hp : p = loopSphere.dual.vert x ∨
      p = loopSphere.dual.vert ((loopSphere.dual.rot⁻¹ * loopSphere.dual.flip) x) := by
    revert hx
    generalize loopSphere.dual.vert x = a
    generalize loopSphere.dual.vert ((loopSphere.dual.rot⁻¹ * loopSphere.dual.flip) x) = b
    revert p a b
    decide
  rcases hp with hp | hp
  · refine ⟨(SimpleClass.dual_involutive ℂ).toPerm, fun i => ?_⟩
    obtain ⟨P⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ i
    refine ⟨?_, (PivotalCategoryB.scalarDim_eq_of_iso ℂ (rightDualIso inferInstance P)).symm.trans
      (PivotalCategoryB.scalarDim_rightDual_of_isSpherical ℂ IsFusion.unit_end i.out)⟩
    exact ⟨(((eqToIso (congrArg (fun X : C => (Xᘁ : C)) (loopAt_of_eq hp.symm i.out))) ⊗ᵢ u) ⊗ᵢ
      eqToIso (loopAt_of_ne (hp ▸ hx.symm) i.out)) ≪≫ ρ_ _ ≪≫ ρ_ _ ≪≫ rightDualIso inferInstance P⟩
  · refine ⟨Equiv.refl _, fun i => ?_⟩
    refine ⟨?_, rfl⟩
    exact ⟨(((eqToIso (congrArg (fun X : C => (Xᘁ : C)) (loopAt_of_ne (hp ▸ hx) i.out)) ≪≫
      rightDualIso inferInstance exactPairingUnit) ⊗ᵢ u) ⊗ᵢ
      eqToIso (loopAt_of_eq hp.symm i.out)) ≪≫ (λ_ _ ⊗ᵢ Iso.refl _) ≪≫ λ_ _⟩

/-- Only a loop of one colour gives the link without a label the label `j`. -/
theorem exists_colour_circle (p : Fin 2) (j : SimpleClass C) : ∃ i₀ : SimpleClass C,
    PivotalCategoryB.scalarDim ℂ i₀.out = PivotalCategoryB.scalarDim ℂ j.out ∧
      ∀ i, i ≠ i₀ → Module.finrank ℂ (loopColour o (loopAt p i.out)
        (fun _ : Fin 1 => (SimpleClass.unit ℂ C).out) 0 ⟶ j.out) = 0 := by
  obtain ⟨σ, hσ⟩ := exists_equiv_loopColour_circle (C := C) (o := o) p
  refine ⟨σ.symm j, ?_, fun i hi => ?_⟩
  · rw [← (hσ _).2, σ.apply_symm_apply]
  · obtain ⟨f⟩ := (hσ i).1
    rw [(Linear.homCongr ℂ f (Iso.refl j.out)).finrank_eq, SimpleClass.finrank_hom_out ℂ
      (IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (C := C)), if_neg]
    exact fun h => hi ((σ.symm_apply_apply i).symm.trans (congrArg σ.symm h))

omit [DaggerCategory C] [IsUnitarySphericalFusion C] [PivotalCategoryB C] in
/-- The space of the vertex of a circle is a line. -/
theorem finrank_circle (i : SimpleClass C) (v : Fin 1) : Module.finrank ℂ
    (𝟙_ C ⟶ boundaryWord loopSphere.dual o (fun v => loopSphere.flip (first.1 v))
      (fun _ => i.out) v) =
      1 := by
  have hw : ∀ x : Fin 2, Module.finrank ℂ (𝟙_ C ⟶ listObj (leg loopSphere.dual o fun _ => i.out)
      (walk loopSphere.dual x)) = 1 := by
    intro x
    have hx : walk loopSphere.dual x = [x, loopSphere.flip x] := by
      rw [walk_eq_iterate (n := 2) loopSphere.dual (by norm_num) (by revert x; decide)
        (by revert x; decide)]
      revert x
      decide
    have hend : Module.finrank ℂ (i.out ⟶ i.out) = 1 := by
      rw [SimpleClass.finrank_hom_out ℂ
        (IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (C := C)), if_pos rfl]
    rw [hx]
    change Module.finrank ℂ (𝟙_ C ⟶ signed (o.1 x) i.out ⊗
      signed (o.1 (loopSphere.dual.flip x)) i.out ⊗ 𝟙_ C) = 1
    rw [o.2 x, (Linear.homCongr ℂ (Iso.refl (𝟙_ C)) (Iso.refl (signed (o.1 x) i.out) ⊗ᵢ
      ρ_ (signed (!o.1 x) i.out))).finrank_eq]
    cases o.1 x
    · refine (FurtherTheory.finrank_unit_hom_tensor_simple_comm ℂ i.out (i.outᘁ : C)).symm.trans ?_
      exact (Semisimple.finrank_unit_hom_tensor i.out (i.outᘁ : C)).trans hend
    · exact (Semisimple.finrank_unit_hom_tensor i.out (i.outᘁ : C)).trans hend
  exact hw _

omit [DaggerCategory C] [IsUnitarySphericalFusion C] [PivotalCategoryB C] in
/-- A labelling of the circle has one index. -/
theorem ext_circle {q q' : NetIndex C loopSphere o first} (h : q.1 0 = q'.1 0) : q = q' := by
  obtain ⟨l, i⟩ := q
  obtain ⟨l', i'⟩ := q'
  obtain rfl : l = l' := funext fun e => by rw [Subsingleton.elim e 0]; exact h
  have hl : l = fun _ => l 0 := funext fun e => by rw [Subsingleton.elim e 0]
  have : ∀ v, Module.finrank ℂ (𝟙_ C ⟶ boundaryWord loopSphere.dual o
      (fun v => loopSphere.flip (first.1 v)) (fun e => (l e).out) v) = 1 := fun v => by
    rw [hl]
    exact finrank_circle (l 0) v
  refine congrArg (Sigma.mk l) (funext fun v => Fin.ext ?_)
  have h1 := (i v).2
  have h2 := (i' v).2
  have h3 := this v
  omega

variable (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- The labelling of the circle by `i`. -/
noncomputable def circleIndex (i : SimpleClass C) : NetIndex C loopSphere o first :=
  ⟨fun _ => i, fun v => ⟨0, by rw [finrank_circle]; exact one_pos⟩⟩

/-- **The plaquette operators of a circle.** Up to phases they have the matrix elements
`d_i d_j / D`. -/
theorem norm_plaquetteColumn_circle (p : Fin 2) (q q' : NetIndex C loopSphere o first) :
    ‖plaquetteColumn loopSphere o first B.1
        (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p
        (configOfIndex q) (configOfIndex q')‖ =
      (PivotalCategoryB.scalarDim ℂ (q.1 0).out).re *
        (PivotalCategoryB.scalarDim ℂ (q'.1 0).out).re /
        ∑ᶠ i : SimpleClass C, (PivotalCategoryB.scalarDim ℂ i.out).re ^ 2 := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  let d : SimpleClass C → ℝ := fun i => (PivotalCategoryB.scalarDim ℂ i.out).re
  have hd : ∀ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out = d i := fun i =>
    Complex.ext rfl (Complex.pos_iff.1
      (scalarDim_pos IsUnitarySphericalFusion.isUnitaryPivotal i)).2.symm
  have hd0 : ∀ i, 0 < d i := scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal
  let W : ℝ := ∑ i, d i ^ 2
  have hW : 0 < W := finsum_sq_re_scalarDim_pos.trans_eq (finsum_eq_sum_of_fintype _)
  have hbase : ∀ v, loopSphere.dual.face (loopSphere.flip (first.1 v)) = v := fun v =>
    (congrArg loopSphere.vert (loopSphere.flip_flip (first.1 v))).trans (first.2 v)
  obtain ⟨σ, hσ⟩ := exists_equiv_loopColour_circle (C := C) (o := o) p
  let net : NetIndex C loopSphere o first →
      space ℂ C loopSphere.dual o (fun v => loopSphere.flip (first.1 v)) := fun q =>
    netState loopSphere o first B.1 (configOfIndex q)
  have hnet : ∀ q q', netCoord B q' (net q) = if q = q' then 1 else 0 := fun q q' => by
    refine (netCoord_netState B q' (configOfIndex q)).trans ?_
    simp only [((netEquiv C loopSphere o first).injective.eq_iff (a := q) (b := q')).symm,
      Subtype.ext_iff]
    rfl
  let x := net (circleIndex (SimpleClass.unit ℂ C))
  let L := fun i : SimpleClass C =>
    loops ℂ loopSphere.dual o (fun v => loopSphere.flip (first.1 v)) (loopAt p i.out)
  let P := plaquette ℂ (C := C) loopSphere.dual o (fun v => loopSphere.flip (first.1 v)) p
  let M : NetIndex C loopSphere o first → NetIndex C loopSphere o first → ℂ := fun q q' =>
    netCoord B q' (P (net q))
  have hM : ∀ q q', plaquetteColumn loopSphere o first B.1
        (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p
        (configOfIndex q) (configOfIndex q') = M q q' := fun q q' =>
    (netCoord_plaquette B p q' (configOfIndex q)).symm
  have hconj : ∀ q q', conj (M q' q) = M q q' := fun q q' => by
    rw [← hM, ← hM]
    exact conj_plaquetteColumn IsUnitarySphericalFusion.isUnitaryPivotal B.1 B.2 p _ _
  let c := fun i => netCoord B (circleIndex (σ i)) (L i x)
  have hL : ∀ i, L i x = c i • net (circleIndex (σ i)) := fun i => ext_netCoord B fun q => by
    rw [map_smul, hnet, smul_eq_mul]
    by_cases hq : circleIndex (σ i) = q
    · subst hq
      rw [if_pos rfl, mul_one]
    · rw [if_neg hq, mul_zero]
      refine netCoord_loops_eq_zero B p _ q i (e := 0) ?_
      obtain ⟨f⟩ := (hσ i).1
      refine (Linear.homCongr ℂ f (Iso.refl (q.1 0).out)).finrank_eq.trans ?_
      rw [SimpleClass.finrank_hom_out ℂ
        (IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (C := C)), if_neg]
      exact fun h => hq (ext_circle h)
  have h1 : L (SimpleClass.unit ℂ C) x = x := by
    obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
    change loops ℂ loopSphere.dual o _ (loopAt p (SimpleClass.unit ℂ C).out) x = x
    rw [loops_congr_iso o _ (loopAt p (SimpleClass.unit ℂ C).out)
      (fun _ : Fin 2 => 𝟙_ C) fun w => by
      by_cases hw : w = p
      · exact ⟨eqToIso (loopAt_of_eq hw _) ≪≫ u⟩
      · exact ⟨eqToIso (loopAt_of_ne hw _)⟩, loops_unit, LinearMap.id_apply]
  have hσ1 : σ (SimpleClass.unit ℂ C) = SimpleClass.unit ℂ C := by
    by_contra h
    have h2 := congrArg (netCoord B (circleIndex (SimpleClass.unit ℂ C))) ((hL _).symm.trans h1)
    rw [map_smul, hnet, hnet, if_pos rfl, if_neg fun e => h (congrArg (fun q => q.1 0) e),
      smul_zero] at h2
    exact zero_ne_one h2
  have hc1 : c (SimpleClass.unit ℂ C) = 1 := by
    change netCoord B (circleIndex (σ (SimpleClass.unit ℂ C))) (L (SimpleClass.unit ℂ C) x) = 1
    rw [h1, hσ1]
    exact (hnet _ _).trans (if_pos rfl)
  have hPL : ∀ i q', c i * M (circleIndex (σ i)) q' =
      d i * M (circleIndex (SimpleClass.unit ℂ C)) q' := fun i q' => by
    have h := congrArg (netCoord B q') (LinearMap.congr_fun
      (plaquette_mul_loops ℂ loopSphere.dual o _ hbase p i.out) x)
    have h' : netCoord B q' (P (L i x)) =
      netCoord B q' (PivotalCategoryB.scalarDim ℂ i.out • P x) := h
    rwa [hL, map_smul, map_smul, map_smul, hd, smul_eq_mul, smul_eq_mul] at h'
  have hP1 : ∀ j, M (circleIndex (SimpleClass.unit ℂ C)) (circleIndex (σ j)) =
      (W : ℂ)⁻¹ * (d j * c j) := fun j => by
    change netCoord B (circleIndex (σ j)) (((∑ᶠ i : SimpleClass C,
      PivotalCategoryB.scalarDim ℂ i.out ^ 2)⁻¹ • ∑ᶠ i : SimpleClass C,
        PivotalCategoryB.scalarDim ℂ i.out • L i) x) = _
    simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum, smul_eq_mul, hL, hnet, hd]
    have hs : ∑ i, (d i : ℂ) * (c i * if circleIndex (σ i) =
        (circleIndex (σ j) : NetIndex C loopSphere o first) then 1 else 0) = d j * c j := by
      rw [Finset.sum_eq_single j (fun i _ hi => by
        rw [if_neg fun e => hi (σ.injective (congrArg (fun q => q.1 0) e)), mul_zero, mul_zero])
        (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl, mul_one]
    rw [hs]
    simp [W]
  have hM1 : ∀ j, ‖M (circleIndex (SimpleClass.unit ℂ C)) (circleIndex (σ j))‖ =
      d j * ‖c j‖ / W := fun j => by
    rw [hP1, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hW.le,
      Real.norm_of_nonneg (hd0 j).le, inv_mul_eq_div]
  have hc : ∀ i, ‖c i‖ = 1 := fun i => by
    have h := congrArg norm (hPL i (circleIndex (SimpleClass.unit ℂ C)))
    have h' := hM1 (SimpleClass.unit ℂ C)
    rw [hσ1, hc1, norm_one, mul_one] at h'
    have hd1 : d (SimpleClass.unit ℂ C) = 1 := by
      change (PivotalCategoryB.scalarDim ℂ (SimpleClass.unit ℂ C).out).re = 1
      rw [scalarDim_unit_out, Complex.one_re]
    rw [norm_mul, norm_mul, h', ← hconj, RCLike.norm_conj, hM1, Complex.norm_real,
      Real.norm_of_nonneg (hd0 i).le, hd1] at h
    have h2 : ‖c i‖ ^ 2 = 1 := by
      have := hd0 i
      field_simp at h
      linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg (c i)) two_ne_zero).1 h2
  have hmain : ∀ i j, ‖M (circleIndex (σ i)) (circleIndex (σ j))‖ = d i * d j / W := fun i j => by
    have h := congrArg norm (hPL i (circleIndex (σ j)))
    rw [norm_mul, norm_mul, hc, hM1, hc, one_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hd0 i).le] at h
    rw [h, mul_div_assoc]
  have hq : ∀ q : NetIndex C loopSphere o first, circleIndex (σ (σ.symm (q.1 0))) = q := fun q =>
    ext_circle (σ.apply_symm_apply (q.1 0))
  have hdσ : ∀ i, d (σ.symm i) = d i := fun i => by
    have h := (hσ (σ.symm i)).2
    rw [σ.apply_symm_apply] at h
    exact (congrArg Complex.re h).symm
  rw [hM, ← hq q, ← hq q', hmain, hdσ, hdσ, hq, hq, finsum_eq_sum_of_fintype]

end FurtherNotions.LevinWen
