/-
Foams between shifted ladder webs with the parameter free.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation
import Canon.Lemmas.FoamCategories.Foamation.OneSum
import Canon.Lemmas.FoamCategories.Sl2.GradedCalculus

/-!
# Foams between shifted webs, the parameter being free

A combination of foams of degree `t - t'` between the ladders `u` and `v` is a 2-morphism from
`u{t}` to `v{t'}` in `FoamCat.Sl2.Foam`, every 2-morphism between these is one, and two are equal
exactly when their difference is a combination of the relations.

## Main definitions

* `FurtherTheory.FreeFoam.cellOf`: the 2-morphism of `FoamDiagrams` of a combination of foams.
* `FurtherTheory.FreeFoam.homOf`: the one of `Foam` between shifted ladders.

## Main results

* `FurtherTheory.FreeFoam.exists_homOf`, `FurtherTheory.FreeFoam.homOf_eq_iff`: these are all the
  2-morphisms, and when they agree.
* `FurtherTheory.FreeFoam.cell_aeval`: polynomials in a foam from an empty ladder to itself.
* `FurtherTheory.FreeFoam.nonempty_iso`, `FurtherTheory.FreeFoam.nonempty_iso_biprod`: isomorphic
  and split ladders.
-/

open CategoryTheory Bicategory Limits PresentedBicategory FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m : ℕ} {x y : Option (Labels m)} {u v w : List (Rung m)} {t t' t'' : ℤ}
  {hu : wordAct Rung.act u x = y} {hv : wordAct Rung.act v x = y}
  {hw : wordAct Rung.act w x = y} {c d e : Cell m}

/-- The 2-morphism of `FoamDiagrams m` between two ladders of a combination of foams. -/
def cellOf (hc : c ∈ foamCells x u v) :
    (homMk u hu : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y) ⟶ homMk v hv :=
  cell _ _ c hc

/-- Its degree is that of the combination. -/
theorem cellOf_mem (hc : c ∈ foamCells x u v) {n : ℤ} (h : c ∈ degreePart n) :
    cellOf (hu := hu) (hv := hv) hc ∈ Grading.deg
      (homMk u hu : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y) (homMk v hv) n :=
  mk_mem_grading_deg Gen.degree (fun x u v ρ h _ => relations_homogeneous x u v ρ h) _ h

/-- Two combinations give the same 2-morphism when they differ by relations. -/
theorem cellOf_eq_iff {hc : c ∈ foamCells x u v} {hd : d ∈ foamCells x u v} :
    (cellOf hc : (homMk u hu : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y) ⟶
      homMk v hv) = cellOf hd ↔ c - d ∈ foamIdeal x u v :=
  cell_eq_cell_iff

/-- Polynomials in a foam from an empty ladder to itself are foams. -/
theorem aeval_mem_cells {x : Option (Labels m)} {c : Cell m} (hc : c ∈ foamCells x [] [])
    (f : Polynomial ℤ) : Polynomial.aeval c f ∈ foamCells x [] [] := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => exact map_add (Polynomial.aeval c) f g ▸ add_mem hf hg
  | monomial n k =>
    rw [Polynomial.aeval_monomial]
    induction n with
    | zero =>
      rw [pow_zero, mul_one, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ k (one_mem_cells _ _)
    | succ n ih => exact pow_succ c n ▸ mul_assoc _ (c ^ n) c ▸ mul_mem_cells ih hc

/-- The foams of the polynomials in a combination are the polynomials in its foam. -/
theorem cell_aeval {a : FoamDiagrams m} {c : Cell m} (hc : c ∈ foamCells a.as [] [])
    (f : Polynomial ℤ) : cell (𝟙 a) (𝟙 a) (Polynomial.aeval c f) (aeval_mem_cells hc f) =
      (Polynomial.aeval (R := ℤ) (A := End (𝟙 a)) (cell (𝟙 a) (𝟙 a) c hc) f : End (𝟙 a)) := by
  let φ : Polynomial ℤ →+* End (𝟙 a) :=
    { toFun := fun f => cell (𝟙 a) (𝟙 a) (Polynomial.aeval c f) (aeval_mem_cells hc f)
      map_one' := cell_congr (map_one _)
      map_mul' := fun f g => cell_congr (by rw [mul_comm, map_mul])
      map_zero' := cell_congr (map_zero _)
      map_add' := fun f g => cell_congr (map_add _ _ _) }
  have h : φ = (Polynomial.aeval (R := ℤ) (A := End (𝟙 a)) (cell (𝟙 a) (𝟙 a) c hc)).toRingHom :=
    Polynomial.ringHom_ext' (RingHom.ext_int _ _)
      ((cell_congr (Polynomial.aeval_X c)).trans
        (Polynomial.aeval_X (R := ℤ) (A := End (𝟙 a)) _).symm)
  exact congrArg (fun ψ => ψ f) h

/-- The 2-morphism of `Foam m` from `u{t}` to `v{t'}` of a combination of foams of degree
`t - t'`. -/
def homOf (hc : c ∈ cellsDeg x u v (t - t')) : Foam.web u t hu ⟶ Foam.web v t' hv :=
  fun _ _ => ⟨cellOf hc.1, cellOf_mem hc.1 hc.2⟩

/-- Two combinations give the same 2-morphism exactly when they differ by relations. -/
theorem homOf_eq_iff {hc : c ∈ cellsDeg x u v (t - t')} {hd : d ∈ cellsDeg x u v (t - t')} :
    (homOf hc : Foam.web u t hu ⟶ Foam.web v t' hv) = homOf hd ↔ c - d ∈ foamIdeal x u v :=
  ⟨fun h => cellOf_eq_iff.1 (congrArg Subtype.val (congrFun (congrFun h PUnit.unit) PUnit.unit)),
    fun h => funext fun _ => funext fun _ => Subtype.ext (cellOf_eq_iff.2 h)⟩

/-- Every 2-morphism between shifted ladders is that of a combination of foams. -/
theorem exists_homOf (η : Foam.web u t hu ⟶ Foam.web v t' hv) :
    ∃ (c : Cell m) (hc : c ∈ cellsDeg x u v (t - t')), η = homOf hc := by
  obtain ⟨c, hc, hdeg, e⟩ := (mem_grading_deg_iff Gen.degree
    (fun x u v ρ h _ => relations_homogeneous x u v ρ h)).1 (η PUnit.unit PUnit.unit).2
  exact ⟨c, ⟨hc, hdeg⟩, funext fun _ => funext fun _ => Subtype.ext e.symm⟩

/-- Composition multiplies the combinations. -/
theorem homOf_comp {hc : c ∈ cellsDeg x u v (t - t')} {hd : d ∈ cellsDeg x v w (t' - t'')}
    (h : c * d ∈ cellsDeg x u w (t - t'') :=
      cellsDeg_of_eq (mul_mem_cellsDeg hc hd) (by omega)) :
    (homOf hc : Foam.web u t hu ⟶ Foam.web v t' hv) ≫ (homOf hd : _ ⟶ Foam.web w t'' hw) =
      homOf h :=
  funext fun p => funext fun q => Subtype.ext (comp_apply_oneSum (homOf hc) (homOf hd) p q)

/-- The composite of two 2-morphisms is that of a congruent combination. -/
theorem homOf_comp_eq (hc : c ∈ cellsDeg x u v (t - t')) (hd : d ∈ cellsDeg x v w (t' - t''))
    (he : e ∈ cellsDeg x u w (t - t'')) (h : c * d - e ∈ foamIdeal x u w) :
    (homOf hc : Foam.web u t hu ⟶ Foam.web v t' hv) ≫ (homOf hd : _ ⟶ Foam.web w t'' hw) =
      homOf he :=
  (homOf_comp (hc := hc) (hd := hd)).trans (homOf_eq_iff.2 h)

/-- The identity of a shifted ladder is the identity foam. -/
theorem homOf_one (h : (1 : Cell m) ∈ cellsDeg x u u (t - t) :=
      cellsDeg_of_eq (one_mem_cellsDeg x u) (sub_self t).symm) :
    (homOf h : Foam.web u t hu ⟶ Foam.web u t hu) = 𝟙 _ := by
  refine Eq.trans ?_ ((Mat_.embedding _).map_id _)
  exact funext fun _ => funext fun _ => Subtype.ext (id_eq_cell _).symm

/-- The 2-morphism of zero is zero. -/
theorem homOf_zero : (homOf (zero_mem (cellsDeg x u v (t - t'))) :
    Foam.web u t hu ⟶ Foam.web v t' hv) = 0 :=
  funext fun _ => funext fun _ => Subtype.ext (cell_zero _ _)

/-- The 2-morphism of a sum is the sum. -/
theorem homOf_add (hc : c ∈ cellsDeg x u v (t - t')) (hd : d ∈ cellsDeg x u v (t - t')) :
    (homOf (add_mem hc hd) : Foam.web u t hu ⟶ Foam.web v t' hv) = homOf hc + homOf hd :=
  funext fun _ => funext fun _ => Subtype.ext (cell_add
    (f := (homMk u hu : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk y)) (g := homMk v hv)
    hc.1 hd.1)

/-- Combinations of foams to 2-morphisms, as a map of groups. -/
def homHom : cellsDeg x u v (t - t') →+ (Foam.web u t hu ⟶ Foam.web v t' hv) where
  toFun c := homOf c.2
  map_zero' := homOf_zero
  map_add' c d := homOf_add c.2 d.2

/-- The 2-morphism of a multiple is the multiple. -/
theorem homOf_smul (k : ℤ) (hc : c ∈ cellsDeg x u v (t - t')) :
    (homOf (Submodule.smul_mem _ k hc) : Foam.web u t hu ⟶ Foam.web v t' hv) = k • homOf hc := by
  let d : cellsDeg x u v (t - t') := ⟨c, hc⟩
  exact (congrArg homHom (int_smul_eq_zsmul inferInstance k d)).trans (map_zsmul homHom k d)

/-- The 2-morphism of a finite sum is the sum. -/
theorem homOf_sum {ι : Type*} (s : Finset ι) {c : ι → Cell m}
    (hc : ∀ i, c i ∈ cellsDeg x u v (t - t')) :
    (homOf (Submodule.sum_mem _ fun i (_ : i ∈ s) => hc i) :
      Foam.web u t hu ⟶ Foam.web v t' hv) = ∑ i ∈ s, homOf (hc i) := by
  let d : ι → cellsDeg x u v (t - t') := fun i => ⟨c i, hc i⟩
  have h : (⟨∑ i ∈ s, c i, Submodule.sum_mem _ fun i _ => hc i⟩ : cellsDeg x u v (t - t')) =
      ∑ i ∈ s, d i := Subtype.ext (AddSubmonoidClass.coe_finsetSum d s).symm
  exact (congrArg homHom h).trans (map_sum homHom d s)

/-- A 2-morphism vanishes exactly when its combination is one of relations. -/
theorem homOf_eq_zero_iff {hc : c ∈ cellsDeg x u v (t - t')} :
    (homOf hc : Foam.web u t hu ⟶ Foam.web v t' hv) = 0 ↔ c ∈ foamIdeal x u v := by
  rw [← homOf_zero, homOf_eq_iff, sub_zero]

/-- **Isomorphic ladders are isomorphic 1-morphisms.** -/
theorem nonempty_iso (h : LadderIso x u v) (t : ℤ) :
    Nonempty (Foam.web u t hu ≅ Foam.web v t hv) := by
  obtain ⟨α, hα, β, hβ, h₁, h₂⟩ := h
  exact ⟨{ hom := homOf (cellsDeg_of_eq hα (sub_self t).symm)
           inv := homOf (cellsDeg_of_eq hβ (sub_self t).symm)
           hom_inv_id := (homOf_comp_eq _ _ _ h₁).trans homOf_one
           inv_hom_id := (homOf_comp_eq _ _ _ h₂).trans homOf_one }⟩

/-- **A split ladder is the sum of the two shifts.** -/
theorem nonempty_iso_biprod (h : SplitsTwo x u v) (t : ℤ) :
    haveI := hasBinaryBiproducts_of_finite_biproducts (Foam.obj m x ⟶ Foam.obj m y)
    Nonempty (Foam.web u t hu ≅ Foam.web v (t - 1) hv ⊞ Foam.web v (t + 1) hv) := by
  have := hasBinaryBiproducts_of_finite_biproducts (Foam.obj m x ⟶ Foam.obj m y)
  obtain ⟨p, hp, q, hq, p', hp', q', hq', e₁, e₂, e₃, e₄, e₅⟩ := h
  have hp : p ∈ cellsDeg x u v (t - (t - 1)) := cellsDeg_of_eq hp (by omega)
  have hq : q ∈ cellsDeg x v u (t - 1 - t) := cellsDeg_of_eq hq (by omega)
  have hp' : p' ∈ cellsDeg x u v (t - (t + 1)) := cellsDeg_of_eq hp' (by omega)
  have hq' : q' ∈ cellsDeg x v u (t + 1 - t) := cellsDeg_of_eq hq' (by omega)
  let B : BinaryBicone (Foam.web v (t - 1) hv) (Foam.web v (t + 1) hv) :=
    { pt := Foam.web u t hu
      fst := homOf hp
      snd := homOf hp'
      inl := homOf hq
      inr := homOf hq'
      inl_fst := (homOf_comp_eq hq hp _ e₁).trans homOf_one
      inl_snd := (homOf_comp_eq hq hp' (zero_mem _) (by rw [sub_zero]; exact e₃)).trans homOf_zero
      inr_fst := (homOf_comp_eq hq' hp (zero_mem _) (by rw [sub_zero]; exact e₄)).trans homOf_zero
      inr_snd := (homOf_comp_eq hq' hp' _ e₂).trans homOf_one }
  refine ⟨biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal B ?_)⟩
  have hpq := cellsDeg_of_eq (mul_mem_cellsDeg hp hq) (show _ = t - t by omega)
  have hpq' := cellsDeg_of_eq (mul_mem_cellsDeg hp' hq') (show _ = t - t by omega)
  change homOf hp ≫ homOf hq + homOf hp' ≫ homOf hq' = 𝟙 _
  rw [homOf_comp_eq hp hq hpq (by rw [sub_self]; exact zero_mem _),
    homOf_comp_eq hp' hq' hpq' (by rw [sub_self]; exact zero_mem _), ← homOf_add, ← homOf_one]
  exact homOf_eq_iff.2 e₅

end FurtherTheory.FreeFoam
