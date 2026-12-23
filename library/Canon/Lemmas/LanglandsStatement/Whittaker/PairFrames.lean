import Canon.LanglandsStatement.ExponentialCrystal
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreePairs

/-!
# Frames of semifree modules and semilinear maps

A cycle of degree zero of a semifree module is a frame when the map out of the unit module that
takes the generator to it is a quasi-isomorphism.  A semilinear map whose extension to the base
change is a quasi-isomorphism therefore takes frames to frames.

## Main results

* `LanglandsStatement.isFrame_iff_quasiIsomorphisms_cycleLift`;
* `LanglandsStatement.IsFrame.apply_pair`: semilinear maps with coCartesian extension keep frames.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

section Unit

variable {A : CommDGAlgCat.{u} k} {N : DGModule A.obj}

/-- The map out of the unit module that takes the generator to a cycle. -/
def cycleLift (v : N.cycles 0) : (SemifreeModule.unit A.obj).toDGModule ⟶ N :=
  (SemifreeModule.unit A.obj).lift (fun _ => v.1) (fun _ => v.2.1)
    fun _ => (show N.d v.1 = 0 from v.2.2).trans
      (map_zero ((SemifreeModule.unit A.obj).extend N fun _ => v.1)).symm

/-- It multiplies the coefficient into the cycle. -/
theorem cycleLift_single (v : N.cycles 0) (r : A.obj.carrier) :
    (cycleLift v).toLinearMap (Finsupp.single PUnit.unit r) = r • v.1 :=
  Finsupp.linearCombination_single _ _ _

/-- The differential of the unit module is that of the algebra. -/
theorem extendD_unit_single (r : A.obj.carrier) :
    (SemifreeModule.unit A.obj).toDGModule.d (Finsupp.single PUnit.unit r) =
      Finsupp.single PUnit.unit (A.obj.d r) := by
  refine (SemifreeModule.extendD_single _ _ _).trans ?_
  show _ + Twist.twist A.obj r • (0 : PUnit.{u + 1} →₀ A.obj.carrier) = _
  exact (congrArg (fun z : PUnit.{u + 1} →₀ A.obj.carrier => Finsupp.single PUnit.unit (A.obj.d r) + z)
    (smul_zero (Twist.twist A.obj r))).trans (add_zero _)

/-- An element of the unit module of one degree is a multiple of the generator by an element of
that degree. -/
theorem exists_eq_single_of_mem {n : ℤ} {x : PUnit.{u + 1} →₀ A.obj.carrier}
    (hx : x ∈ (SemifreeModule.unit A.obj).toDGModule.deg n) :
    ∃ r ∈ A.obj.deg n, x = Finsupp.single PUnit.unit r :=
  ⟨x PUnit.unit, (sub_zero n) ▸ hx PUnit.unit, Finsupp.unique_single x⟩

/-- A cycle is a frame exactly when the map out of the unit module to it is a quasi-isomorphism. -/
theorem isFrame_iff_quasiIsomorphisms_cycleLift (v : N.cycles 0) :
    IsFrame N v ↔ DGModule.quasiIsomorphisms A.obj (cycleLift v) := by
  have hmem : ∀ {n : ℤ} {r : A.obj.carrier}, r ∈ A.obj.deg n →
      (Finsupp.single PUnit.unit r : PUnit.{u + 1} →₀ A.obj.carrier) ∈
        (SemifreeModule.unit A.obj).toDGModule.deg n := fun hr =>
    (SemifreeModule.unit A.obj).single_mem hr (add_zero _)
  refine ⟨fun h n => ⟨fun z hz => ?_, fun x hx hb => ?_⟩, fun h n => ⟨fun z hz => ?_,
    fun r hr hdr hb => ?_⟩⟩
  · obtain ⟨r, hr, hdr, hb⟩ := (h n).1 z hz
    refine ⟨Finsupp.single PUnit.unit r, ⟨hmem hr, ?_⟩, ?_⟩
    · exact (extendD_unit_single r).trans ((congrArg (Finsupp.single PUnit.unit) hdr).trans (Finsupp.single_zero _))
    · exact (congrArg (· - z ∈ N.boundaries n) (cycleLift_single v r)).mpr hb
  · obtain ⟨r, hr, rfl⟩ := exists_eq_single_of_mem hx.1
    replace hb := (congrArg (· ∈ N.boundaries n) (cycleLift_single v r)).mp hb
    have hdr : A.obj.d r = 0 :=
      Finsupp.single_eq_zero.1 ((extendD_unit_single r).symm.trans hx.2)
    obtain ⟨b, hb', rfl⟩ := (h n).2 r hr hdr hb
    exact AddSubgroup.mem_map.2 ⟨_, hmem hb', extendD_unit_single b⟩
  · obtain ⟨x, hx, hb⟩ := (h n).1 z hz
    obtain ⟨r, hr, rfl⟩ := exists_eq_single_of_mem hx.1
    replace hb := (congrArg (· - z ∈ N.boundaries n) (cycleLift_single v r)).mp hb
    exact ⟨r, hr, Finsupp.single_eq_zero.1 ((extendD_unit_single r).symm.trans hx.2), hb⟩
  · obtain ⟨y, hy, hdy⟩ := AddSubgroup.mem_map.1 ((h n).2 (Finsupp.single PUnit.unit r)
      ⟨hmem hr, (extendD_unit_single r).trans ((congrArg (Finsupp.single PUnit.unit) hdr).trans (Finsupp.single_zero _))⟩
      ((congrArg (· ∈ N.boundaries n) (cycleLift_single v r)).mpr hb))
    obtain ⟨b, hb', rfl⟩ := exists_eq_single_of_mem hy
    exact ⟨b, hb', Finsupp.single_injective _ ((extendD_unit_single b).symm.trans hdy)⟩

end Unit

/-- A cycle of degree zero pushed along a map of pairs. -/
def pushCycle {X Y : SemifreePair k} (f : X ⟶ Y) (v : X.module.toDGModule.cycles 0) :
    Y.module.toDGModule.cycles 0 :=
  ⟨DGModuleOver.Hom.apply f v.1, DGModuleOver.Hom.apply_mem f v.2.1,
    (DGModuleOver.Hom.apply_d f v.1).symm.trans
      ((congrArg (DGModuleOver.Hom.apply f) (show X.module.toDGModule.d v.1 = 0 from v.2.2)).trans
        (map_zero f.map.toLinearMap))⟩

/-- The differential of a cycle is zero. -/
private theorem d_eq_zero_of_mem_cycles {R : DGAlgCat.{u} k} {M : DGModule R} {n : ℤ} {x : M.carrier}
    (hx : x ∈ M.cycles n) : M.d x = 0 :=
  hx.2

/-- A semilinear map whose extension to the base change is a quasi-isomorphism takes frames to
frames. -/
theorem IsFrame.apply_pair {X Y : SemifreePair k} {f : X ⟶ Y}
    (hf : DGModule.quasiIsomorphisms Y.alg.1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)))
    {v : X.module.toDGModule.cycles 0} (hv : IsFrame (R := X.alg.1) X.module.toDGModule v) :
    IsFrame (R := Y.alg.1) Y.module.toDGModule (pushCycle f v) := by
  let φ := DGModuleOver.Hom.algHom f
  let b := SemifreeModule.baseChangeHom (M := SemifreeModule.unit X.alg.1.obj) φ (cycleLift v)
  have hb : DGModule.quasiIsomorphisms Y.alg.1.obj b :=
    SemifreeModule.quasiIsomorphisms_baseChangeHom _ _
      ((isFrame_iff_quasiIsomorphisms_cycleLift v).1 hv)
  let c := b ≫ DGModule.baseChangeLift φ (DGModuleOver.Hom.map f)
  have hc : DGModule.quasiIsomorphisms Y.alg.1.obj c :=
    MorphismProperty.comp_mem _ _ _ hb hf
  refine (isFrame_iff_quasiIsomorphisms_cycleLift _).2 fun n => ?_
  have he : ∀ x, (cycleLift (pushCycle f v)).toLinearMap x = c.toLinearMap x := by
    intro (x : PUnit.{u + 1} →₀ Y.alg.1.obj.carrier)
    obtain ⟨r, rfl⟩ : ∃ r, x = Finsupp.single PUnit.unit r := ⟨_, Finsupp.unique_single x⟩
    refine (cycleLift_single _ r).trans ?_
    let U := (SemifreeModule.unit X.alg.1.obj).baseChange φ
    have h₁ : c.toLinearMap (U.gen PUnit.unit).val = (pushCycle f v).1 := by
      refine (congrArg (DGModule.baseChangeLift φ (DGModuleOver.Hom.map f)).toLinearMap
        (SemifreeModule.baseChangeHom_gen φ (cycleLift v) PUnit.unit)).trans ?_
      refine Eq.trans ?_ (congrArg (DGModuleOver.Hom.apply f)
        (((cycleLift_single v 1).trans (one_smul _ _))))
      exact congrArg (fun e => e.toLinearMap ((cycleLift v).toLinearMap
        (Finsupp.single PUnit.unit 1))) (DGModule.toBaseChangeHom_baseChangeLift φ (DGModuleOver.Hom.map f))
    rw [← h₁]
    refine ((c.toLinearMap.map_smul r _).symm.trans (congrArg c.toLinearMap ?_))
    show r • Finsupp.single PUnit.unit (1 : Y.alg.1.obj.carrier) = _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hu : ((SemifreeModule.unit Y.alg.1.obj).toDGModule.d :
      (PUnit.{u + 1} →₀ Y.alg.1.obj.carrier) → _) =
      ((SemifreeModule.unit X.alg.1.obj).baseChange φ).toDGModule.d := by
    refine funext fun x => congrArg (fun δ => SemifreeModule.extendD _ δ x) (funext fun _ => ?_)
    exact (Finsupp.mapRange_zero (hf := map_zero φ.toAlgHom)).symm
  refine ⟨fun z hz => ?_, fun x hx hxb => ?_⟩
  · obtain ⟨x, hx, hxb⟩ := (hc n).1 z hz
    refine ⟨x, ⟨hx.1, (congrFun hu x).trans (d_eq_zero_of_mem_cycles hx)⟩, ?_⟩
    exact (congrArg (· - z ∈ Y.module.toDGModule.boundaries n) (he x)).mpr hxb
  · obtain ⟨y, hy, hdy⟩ := AddSubgroup.mem_map.1 ((hc n).2 x
      ⟨hx.1, (congrFun hu x).symm.trans (d_eq_zero_of_mem_cycles hx)⟩ ((congrArg (· ∈ Y.module.toDGModule.boundaries n) (he x)).mp hxb))
    exact AddSubgroup.mem_map.2 ⟨y, hy, (congrFun hu y).trans hdy⟩

end LanglandsStatement

end
