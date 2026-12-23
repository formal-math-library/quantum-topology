import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.DG.TupleTensorEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.LanglandsTheory.UnitAssociative.FieldKunneth

/-!
# The map to the tensor products at the level of constant forms

Over an algebra whose homology is a field in degree zero and vanishes elsewhere the map of a tuple
to its tensor products gives, at the level of the forms on a point, a tensor product on homology.

## Main results

* `LanglandsTheory.isHomologyTensor_level_toTransport`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry DerivedGeometry.Koszul
  CommDGAlgCat DirectSum

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k}

/-- Without classes in a degree every cycle of that degree bounds. -/
theorem exists_primitive_of_subsingleton {m : ℤ} [Subsingleton (R.homologyModule m)]
    {a : R.obj.carrier} (ha : a ∈ R.obj.deg m) (hd : R.obj.d a = 0) :
    ∃ b ∈ R.obj.deg (m + 1), R.obj.d b = a :=
  (toHomologyModule_eq_zero_iff (A := R) ⟨a, ha, hd⟩).1 (Subsingleton.elim _ _)

/-- An injective map of algebras reflects degrees. -/
theorem mem_deg_of_injective (c : R ⟶ R') (hc : Function.Injective c.hom.toAlgHom)
    {a : R.obj.carrier} {m : ℤ} (ha : c.hom.toAlgHom a ∈ R'.obj.deg m) : a ∈ R.obj.deg m := by
  have h : decompose R.obj.deg a m = a := hc ((CommDGAlgCat.map_decompose c a m).trans
    (decompose_of_mem_same _ ha))
  exact h ▸ SetLike.coe_mem _

/-- An isomorphism of algebras carries the vanishing of the homology off degree zero. -/
theorem exists_primitive_of_bijective (c : R ⟶ R') (hc : Function.Bijective c.hom.toAlgHom)
    (hR : ∀ m : ℤ, m ≠ 0 → ∀ a ∈ R.obj.deg m, R.obj.d a = 0 →
      ∃ b ∈ R.obj.deg (m + 1), R.obj.d b = a) :
    ∀ m : ℤ, m ≠ 0 → ∀ a ∈ R'.obj.deg m, R'.obj.d a = 0 →
      ∃ b ∈ R'.obj.deg (m + 1), R'.obj.d b = a := by
  intro m hm a ha hd
  obtain ⟨a, rfl⟩ := hc.2 a
  have hmem : a ∈ R.obj.deg m := mem_deg_of_injective c hc.1 ha
  obtain ⟨b, hb, hdb⟩ := hR m hm a hmem (hc.1 ((c.hom.map_d a).trans
    (hd.trans (map_zero c.hom.toAlgHom).symm)))
  exact ⟨_, c.hom.map_mem hb, (c.hom.map_d b).symm.trans (congrArg c.hom.toAlgHom hdb)⟩

/-- An isomorphism of algebras carries the field in degree zero. -/
theorem isField_zeroHomology_of_bijective (c : R ⟶ R') (hc : Function.Bijective c.hom.toAlgHom)
    (hF : IsField R.zeroHomology) : IsField R'.zeroHomology := by
  have hb : Function.Bijective (zeroHomologyMap c) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, hy, hd⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hx
      obtain ⟨y, rfl⟩ := hc.2 y
      exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨y, mem_deg_of_injective c hc.1 hy, hc.1 ((c.hom.map_d y).trans hd)⟩
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, hx⟩ := hc.2 y.1
      refine ⟨toZeroHomology R ⟨x, mem_deg_of_injective c hc.1 (hx ▸ y.2.1), hc.1 ?_⟩, ?_⟩
      · exact (c.hom.map_d x).trans ((congrArg R'.obj.d hx).trans
          (y.2.2.trans (map_zero c.hom.toAlgHom).symm))
      · exact congrArg (Ideal.Quotient.mk _) (Subtype.ext hx)
  exact (RingEquiv.ofBijective _ hb).symm.toMulEquiv.isField hF

variable (X : SemifreeTuple k) {m : ℕ} (α : X.index ⟶ FinPtd.of.{u} m)

/-- **At the level of constant forms the map to the tensor products is a tensor product on
homology**, over a field algebra. -/
theorem isHomologyTensor_level_toTransport (hF : IsField X.alg.1.zeroHomology)
    (hR : ∀ m : ℤ, m ≠ 0 → ∀ a ∈ X.alg.1.obj.deg m, X.alg.1.obj.d a = 0 →
      ∃ b ∈ X.alg.1.obj.deg (m + 1), X.alg.1.obj.d b = a)
    (j : Fin m) (hne : (fibre α j).Nonempty) :
    IsHomologyTensor
      (tupleExtension (SemifreeTuples.toTransport X (𝟙 X.alg.1) α).hom (op ⦋0⦌)) j := by
  let Y : SemifreeTuple k := transportTuple X (𝟙 X.alg.1) α
  let F := (SemifreeTuples.toTransport X (𝟙 X.alg.1) α).hom
  suffices key : ∀ G : X.level (op ⦋0⦌) ⟶ Y.level (op ⦋0⦌), G.algHom = 𝟙 _ →
      G.indexHom = α → X.constants (op ⦋0⦌) ≫ G = F ≫ Y.constants (op ⦋0⦌) →
      IsHomologyTensor G j from
    key _ ((tupleExtension_algHom _ _).trans (formsMap_id X.alg _)) (tupleExtension_indexHom _ _)
      (constants_tupleExtension _ _)
  rintro ⟨ψ, β, g⟩ hψ hβ hconst
  obtain rfl : ψ = 𝟙 _ := hψ
  obtain rfl : α = β := hβ.symm
  let c := (constIncl X.alg.1).app (op ⦋0⦌)
  let N : Fin X.index.card → SemifreeModule ((tensorForms X.alg.1).obj (op ⦋0⦌)).obj :=
    X.levelModule (op ⦋0⦌)
  have hgen : ∀ i : Gens N (fibre α j), (g j).toFun (genTuple i) =
      ((Y.levelModule (op ⦋0⦌) j).gen i).val := fun i => by
    refine (congrArg (g j).toFun (baseChangeElements_genTuple X.obj c.hom i).symm).trans ?_
    refine (SemifreeTuple.constants_comp_maps (⟨𝟙 _, α, g⟩ : X.level (op ⦋0⦌) ⟶ Y.level (op ⦋0⦌))
      j (genTuple i)).symm.trans ?_
    rw [hconst]
    change ((crossing α _ _).negOnePow : ℤ) • (Y.obj j).toBaseChange c.hom
      ((semifreeTensorMap (𝟙 X.alg.1.obj) X.obj (fibre α j)).toFun (genTuple i)) = _
    rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    · refine (congrArg ((Y.obj j).toBaseChange c.hom)
        (semifreeTensorMap_genTuple (𝟙 X.alg.1.obj) X.obj (fibre α j) i)).trans ?_
      change Finsupp.mapRange.addMonoidHom _ (Finsupp.single i 1) = Finsupp.single i 1
      rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
      exact congrArg _ (map_one c.hom.toAlgHom)
    rintro a ha b hb ⟨-, l, l', hl, hl', h⟩
    have hk : ∀ e, e ∈ fibre (α ≫ 𝟙 Y.index : X.index ⟶ Y.index) j → α e = some j := fun e he => by
      have he' : (α e).bind some = some j := mem_fibre.1 he
      rwa [Option.bind_fun_some] at he'
    obtain rfl := Option.some_injective _ (hl.symm.trans (hk a ha))
    obtain rfl := Option.some_injective _ (hl'.symm.trans (hk b hb))
    exact lt_irrefl _ h
  let Q : DGModule ((tensorForms X.alg.1).obj (op ⦋0⦌)).obj :=
    (Y.levelModule (op ⦋0⦌) j).toDGModule
  obtain ⟨L, hL⟩ := exists_semifreeTensor_lift (M := N) (Q := Q) (g j)
  have hid : ∀ x : Gens N (fibre α j) →₀ ((tensorForms X.alg.1).obj (op ⦋0⦌)).obj.carrier,
      L.toLinearMap x = x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => exact map_zero L.toLinearMap
    | add x y hx hy => exact (map_add L.toLinearMap x y).trans (congrArg₂ (· + ·) hx hy)
    | single i r =>
      have h : Finsupp.single i r =
          r • Finsupp.single i (1 : ((tensorForms X.alg.1).obj (op ⦋0⦌)).obj.carrier) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h]
      refine (L.toLinearMap.map_smul r _).trans (congrArg (r • ·) ?_)
      refine (congrArg L.toLinearMap (semifreeTensorMap_genTuple _ N _ i).symm).trans ?_
      exact (hL _).trans (hgen i)
  exact isHomologyTensor_of_tensor (M := N) α g j
    (isField_zeroHomology_of_bijective c DGModule.constIncl_zero_bijective hF)
    (exists_primitive_of_bijective c DGModule.constIncl_zero_bijective hR) hne L
    (DGModule.quasiIsomorphisms_of_bijective
      ⟨fun x y h => ((hid x).symm.trans h).trans (hid y), fun y => ⟨y, hid y⟩⟩
      fun _ y hy => ⟨y, hy, hid y⟩) hL

end LanglandsTheory

end
