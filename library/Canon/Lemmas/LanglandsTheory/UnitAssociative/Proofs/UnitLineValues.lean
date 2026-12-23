import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LevelZero
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TensorValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitFieldValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.ThreeStepVanishing
import Canon.Lemmas.LanglandsTheory.UnitAssociative.UnitPoints

/-!
# The values at field points of the unit section are lines

At a field point of the unit locus over an algebraically closed field the value of a section is a
line in degree zero, as soon as there is over it a point of three steps, each step that point, at
whose restrictions the moves are tensor products on homology and whose two restrictions to the
second operators are joined over the output: then the two bracketings are one product of three
copies of the value.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main definitions and results

* `LanglandsTheory.UnitAssociative.HasUnitTriples`: the supply of points of three steps;
* `LanglandsTheory.UnitAssociative.line_of_hasUnitTriples`: the values over closed fields;
* `LanglandsTheory.UnitAssociative.fieldValues_unitSection_of_hasUnitTriples`: at all fields.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement CommDGAlgCat
open LanglandsStatement.FactorisationOperad (toFinPtd)

namespace LanglandsTheory.UnitAssociative

section Modules

variable {k : Type u} [CommRing k]

/-- Homology lives in degree zero and there classes are multiples of each non-zero one. -/
abbrev IsLineAt (A : ModuleTuple.{u} k) (i : Fin A.index.card) : Prop :=
  (∀ (q : ℤ) (x : (A.obj i).homology q), x ≠ 0 → q = 0) ∧
    ∀ x : (A.obj i).homology 0, x ≠ 0 → ∀ z, ∃ t : A.alg.zeroHomology, t • x = z

/-- A map with one input that is bijective on homology and onto on scalars keeps lines. -/
theorem isLineAt_iff_of_unary {A B : ModuleTuple.{u} k} (G : A ⟶ B) {i : Fin A.index.card}
    {j : Fin B.index.card} (hi : Koszul.fibre G.indexHom j = {i})
    (hb : ∀ n, Function.Bijective (unaryClass G j hi n))
    (hs : Function.Surjective (zeroHomologyMap G.algHom)) : IsLineAt A i ↔ IsLineAt B j := by
  refine ⟨fun h => ⟨fun q y hy => ?_, fun y hy w => ?_⟩,
    fun h => ⟨fun q x hx => ?_, fun x hx z => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (hb q).2 y
    exact h.1 q x fun e => hy (by rw [e, map_zero])
  · obtain ⟨x, rfl⟩ := (hb 0).2 y
    obtain ⟨z, rfl⟩ := (hb 0).2 w
    obtain ⟨t, ht⟩ := h.2 x (fun e => hy (by rw [e, map_zero])) z
    exact ⟨zeroHomologyMap G.algHom t, by rw [← unaryClass_smul, ht]⟩
  · exact h.1 q _ ((map_ne_zero_iff _ (hb q).1).2 hx)
  · obtain ⟨s, hs'⟩ := h.2 _ ((map_ne_zero_iff _ (hb 0).1).2 hx) (unaryClass G j hi 0 z)
    obtain ⟨t, ht⟩ := exists_unaryClass_smul_eq G hi hs s x
    exact ⟨t, (hb 0).1 (ht.trans hs')⟩

/-- At level zero of the forms lines are those of the tuple. -/
theorem isLineAt_level_iff (T : SemifreeTuple k) (i : Fin T.index.card) :
    IsLineAt (T.level (op ⦋0⦌)) i ↔ IsLineAt T.toModuleTuple i := by
  let g (n : ℤ) := DGModule.homologyMapAlong ((constIncl T.alg.1).app (op ⦋0⦌))
    (DGModule.toBaseChangeHom ((constIncl T.alg.1).app (op ⦋0⦌)).hom (T.obj i)) n
  have hg : ∀ n, Function.Bijective (g n) :=
    SemifreePair.homologyMapAlong_toLevel_bijective (T.obj i)
  have hs := zeroHomologyMap_constIncl_bijective T.alg.1
  refine ⟨fun h => ⟨fun q x hx => h.1 q (g q x) ((map_ne_zero_iff _ (hg q).1).2 hx),
    fun x hx z => ?_⟩, fun h => ⟨fun q y hy => ?_, fun y hy w => ?_⟩⟩
  · obtain ⟨s, hs'⟩ := h.2 (g 0 x) ((map_ne_zero_iff _ (hg 0).1).2 hx) (g 0 z)
    obtain ⟨t, rfl⟩ := hs.2 s
    exact ⟨t, (hg 0).1 (((g 0).map_smulₛₗ t x).trans hs')⟩
  · obtain ⟨x, rfl⟩ := (hg q).2 y
    exact h.1 q x fun e => hy ((congrArg (g q) e).trans (g q).map_zero)
  · obtain ⟨x, rfl⟩ := (hg 0).2 y
    obtain ⟨z, rfl⟩ := (hg 0).2 w
    obtain ⟨t, ht⟩ := h.2 x (fun e => hy ((congrArg (g 0) e).trans (g 0).map_zero)) z
    exact ⟨zeroHomologyMap ((constIncl T.alg.1).app (op ⦋0⦌)) t,
      ((g 0).map_smulₛₗ t x).symm.trans (congrArg (g 0) ht)⟩

/-- Lines descend along a base change from a field. -/
theorem exists_smul_eq_of_baseChange {K L V V' : Type*} [CommRing K] [CommRing L] [Nontrivial L]
    [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module L V'] {φ : K →+* L}
    {g : V →ₛₗ[φ] V'} (hg : g.IsSemilinearBaseChange) (hK : IsField K)
    (h : ∀ x y : V', y ≠ 0 → ∃ c : L, x = c • y) (x y : V) (hy : y ≠ 0) :
    ∃ c : K, x = c • y := by
  let := hK.toField
  let := φ.toAlgebra
  let := Module.compHom V' φ
  have : IsScalarTower K L V' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  by_contra hx
  obtain ⟨f, hfx, hfy⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := Submodule.span K {y}) (x := x)
    (fun h => hx ((Submodule.mem_span_singleton.1 h).imp fun _ e => e.symm)) inferInstance
  obtain ⟨f', hfy', -⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := (⊥ : Submodule K V)) (x := y) (fun h => hy ((Submodule.mem_bot K).1 h)) inferInstance
  have hl : ∀ (e : V →ₗ[K] K) v, (IsBaseChange.lift hg ((Algebra.linearMap K L).comp e)) (g v) =
      φ (e v) := fun e v => IsBaseChange.lift_eq hg _ v
  have hgy : g y ≠ 0 := fun e => hfy' (φ.injective (by
    rw [← hl, e, map_zero, map_zero]))
  obtain ⟨c, hc⟩ := h (g x) (g y) hgy
  have hf₀ : f y = 0 := (Submodule.mem_bot K).1 (hfy ▸
    Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self y))
  exact hfx (φ.injective (by rw [← hl, hc, map_smul, hl, hf₀, map_zero, smul_zero]))

end Modules

section Sections

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation toFinPtd.{u + 1})}
  {k : Type u} [Field k] {β : W ⟶ DGAlgebra k} {n : ℕ}
  {σ : ComposableArrows FactorisationOperad.{u + 1} n} {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s) {x y : SubOperation toFinPtd σ}

include hs in
/-- Over a field algebra scalars are a field. -/
theorem isField_scalars_section {P : PartPoint ω σ x} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hS : IsFieldAlgebra S) (hP : β.app _ P.val = algebraVertex S) :
    IsField (vertexTuple (s.app _ P.point)).alg.zeroHomology := by
  have hv : algebraVertex (tupleOf (s.app (op ⦋0⦌) P.point)).alg = algebraVertex S := by
    have h : (moduleFamilyToAlgebra k).app _ (tupleVertex (tupleOf (s.app (op ⦋0⦌) P.point))) =
        algebraVertex (tupleOf (s.app (op ⦋0⦌) P.point)).alg := rfl
    rw [tupleVertex_tupleOf] at h
    exact h.symm.trans ((moduleFamilyToAlgebra_section hs P.point).trans hP)
  exact (zeroHomologyPointEquiv (tupleOf (s.app (op ⦋0⦌) P.point)).alg.1).toMulEquiv.isField
    ((algebraVertex_inj hv).symm ▸ hS.1)

omit hs in
/-- Lines at level zero of a vertex are those of its tuple. -/
theorem isLineAt_vertexTuple_iff {v : (moduleFamily k) _⦋0⦌} {T : SemifreeTuple k}
    (h : tupleOf v = T) {j : Fin (vertexTuple v).index.card} {i : Fin T.index.card}
    (hij : (j : ℕ) = i) : IsLineAt (vertexTuple v) j ↔ IsLineAt T.toModuleTuple i := by
  subst h
  obtain rfl := Fin.ext hij
  exact isLineAt_level_iff _ j

omit hs in
/-- Vanishing at level zero of a vertex is that of its tuple. -/
theorem homologyVanishes_vertexTuple_iff {v : (moduleFamily k) _⦋0⦌} {T : SemifreeTuple k}
    (h : tupleOf v = T) {j : Fin (vertexTuple v).index.card} {i : Fin T.index.card}
    (hij : (j : ℕ) = i) (n : ℤ) :
    ((vertexTuple v).obj j).HomologyVanishes n ↔ (T.obj i).toDGModule.HomologyVanishes n := by
  subst h
  obtain rfl := Fin.ext hij
  exact homologyVanishes_level_iff

omit hs in
/-- Where homology does not vanish there is a non-zero class. -/
theorem exists_ne_zero_iff {A : CommDGAlgCat.{u} k} {N : DGModule A.obj} {n : ℤ} :
    (∃ x : N.homology n, x ≠ 0) ↔ ¬ N.HomologyVanishes n := by
  refine ⟨fun ⟨x, hx⟩ hv => hx ?_, fun h => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 (hv x.2))
  · by_contra! hc
    exact h fun x hx => AddSubgroup.mem_addSubgroupOf.1
      ((QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : N.cycles n)).1 (hc _))

end Sections

section Points

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation toFinPtd.{u + 1})}
  {k : Type u} [Field k] [CharZero k] {β : W ⟶ DGAlgebra k}
  (F : nerve FactorisationOperad.{u + 1} ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

/-- **The middle step at a point of three steps is a line** when the outer ones have homology, the
moves at the point and at the restriction are tensor products on homology, and the restrictions
are joined over the output. -/
theorem middle_line_of_point {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hS : IsFieldAlgebra S)
    (a z b b' : W _⦋0⦌) (ρz : SSet.Edge a z) (ρ : SSet.Edge a b) (ρ' : SSet.Edge a b')
    (j : SSet.Edge b' b) (t t' q : W _⦋2⦌)
    (ha₀ : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel toFinPtd leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
        (0 : Fin 1))))
    (ha₀' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps).obj
      (partAtLevel toFinPtd rightSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
        (0 : Fin 1))))
    (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel toFinPtd leftSteps (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _)
        (0 : Fin 1))))
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation threeSteps).obj
      (partAtLevel toFinPtd threeSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _)
        (0 : Fin 1))))
    (haR : β.app _ a = algebraVertex S) (hρz : β.app _ ρz.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (ht : IsRestrictedTriangle (ω := ω) (β := β) leftSteps (0 : Fin 1) a b z ρ ρz t)
    (ht' : IsRestrictedTriangle (ω := ω) (β := β) rightSteps (0 : Fin 1) a b' z ρ' ρz t')
    (hq : ω.app _ q = ComposableArrows.mk₂ (𝟙 (Translations.stepsOperation.{u} 1))
      (Hecke.toOutputPart (Translations.stepsOperation.{u} 1)))
    (hqβ : β.app _ q = (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 (β.app _ a)))
    (hq₂ : W.δ 2 q = j.edge) (hq₁ : W.δ 1 q = W.δ 0 t') (hq₀ : W.δ 0 q = W.δ 0 t)
    (H : ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1)
      (Fin.le_last 1) (0 : Fin 1) a ha₀).map (sectionAt F hF leftSteps))) i)
    (H₁ : ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1)
      (Fin.le_last 1) (0 : Fin 1) a ha₀').map (sectionAt F hF rightSteps))) i)
    (H' : ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2)
      (0 : Fin 1) b hb).map (sectionAt F hF leftSteps))) i)
    {p₁ p₂ p₃ : Fin (vertexTuple ((sectionAt F hF threeSteps).app _
      (pointOf _ a ha).point)).index.card}
    (h₁ : (p₁ : ℕ) = 0) (h₂ : (p₂ : ℕ) = 1) (h₃ : (p₃ : ℕ) = 2) {n₁ n₃ : ℤ}
    {x₁ : ((vertexTuple ((sectionAt F hF threeSteps).app _
      (pointOf _ a ha).point)).obj p₁).homology n₁} (hx₁ : x₁ ≠ 0)
    {x₃ : ((vertexTuple ((sectionAt F hF threeSteps).app _
      (pointOf _ a ha).point)).obj p₃).homology n₃} (hx₃ : x₃ ≠ 0) :
    IsLineAt (vertexTuple ((sectionAt F hF threeSteps).app _ (pointOf _ a ha).point)) p₂ := by
  have hz₀ : W.δ 0 (W.δ 0 t) = z := by
    rw [← ρz.tgt_eq, ← ht.long_side]
    exact SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) t
  have hz₀' : W.δ 0 (W.δ 0 t') = z := by
    rw [← ρz.tgt_eq, ← ht'.long_side]
    exact SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) t'
  have hzl : ω.app _ z = ComposableArrows.mk₀ ((SubOperation.toOperation leftSteps).obj
      (partAtLevel toFinPtd leftSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))) := by
    rw [← hz₀, SSet.δ_naturality_apply, SSet.δ_naturality_apply, ht.operation_t]
    exact ComposableArrows.ext₀ rfl
  have hzr : ω.app _ z = ComposableArrows.mk₀ ((SubOperation.toOperation rightSteps).obj
      (partAtLevel toFinPtd rightSteps (i := 2) (l := 2) (j := 2) le_rfl le_rfl (0 : Fin 1))) := by
    rw [← hz₀', SSet.δ_naturality_apply, SSet.δ_naturality_apply, ht'.operation_t]
    exact ComposableArrows.ext₀ rfl
  have hj : ω.app _ j.edge = ComposableArrows.mk₁ (𝟙 (Translations.stepsOperation.{u} 1)) := by
    rw [← hq₂, SSet.δ_naturality_apply, hq, nerve.δ₂_mk₂_eq]
  have hb' : ω.app _ b' = ComposableArrows.mk₀ (Translations.stepsOperation.{u} 1) := by
    rw [← j.src_eq, SSet.δ_naturality_apply, hj]
    exact ComposableArrows.ext₀ rfl
  have hbR : β.app _ b = algebraVertex S := by
    rw [← ρ.tgt_eq, SSet.δ_naturality_apply, ht.algebra_ρ, haR]
    exact SSet.δ_comp_σ_self_apply 0 _
  have hb'R : β.app _ b' = algebraVertex S := by
    rw [← ρ'.tgt_eq, SSet.δ_naturality_apply, ht'.algebra_ρ, haR]
    exact SSet.δ_comp_σ_self_apply 0 _
  have hu : ω.app _ j.edge = (nerve _).σ 0 (ω.app _ b') := by
    rw [hj, hb']
    exact (nerve.σ₀_mk₀_eq _).symm
  have huβ : β.app _ j.edge = (DGAlgebra k).σ 0 (β.app _ b') := by
    rw [hb'R, ← haR, ← hq₂, SSet.δ_naturality_apply, hqβ]
    exact SSet.δ_comp_σ_succ_apply (1 : Fin 2) _
  have htu : ω.app _ q = (nerve _).σ 0 (ω.app _ (W.δ 1 q)) := by
    rw [SSet.δ_naturality_apply, hq, nerve.δ₁_mk₂_eq, Category.id_comp]
    exact (σ₀_mk₁ rfl _).symm
  have hs := isCorrespondenceSection_sectionAt F hF leftSteps
  have hA := isField_scalars_section hs hS
    (P := pointOf (partAtLevel toFinPtd leftSteps (i := 0) (l := 0) (j := 2) le_rfl
      (Fin.zero_le _) (0 : Fin 1)) a ha₀) (by rw [val_pointOf]; exact haR)
  have hA' := isField_scalars_section hs hS
    (P := pointOf (partAtLevel toFinPtd leftSteps (i := 1) (l := 1) (j := 2) le_rfl
      (Fin.le_last _) (0 : Fin 1)) b hb) (by rw [val_pointOf]; exact hbR)
  have hA₁ := isField_scalars_section (isCorrespondenceSection_sectionAt F hF rightSteps) hS
    (P := pointOf (partAtLevel toFinPtd rightSteps (i := 0) (l := 0) (j := 2) le_rfl
      (Fin.zero_le _) (0 : Fin 1)) a ha₀') (by rw [val_pointOf]; exact haR)
  exact middle_line_of_threePoints F hF a z ρz ha ha₀ hzl ha₀' hzr hρz b hb ρ ht.operation_ρ
    ht.algebra_ρ t ht.operation_t ht.first_side ht.long_side b' ht'.operation_b ρ' ht'.operation_ρ
    ht'.algebra_ρ t' ht'.operation_t ht'.first_side ht'.long_side j hu huβ q htu hq₂ hq₀ hq₁
    (IsTensorMove.of_isHomologyTensor hA H) (IsTensorMove.of_isHomologyTensor hA₁ H₁) H' hA hA'
    (Fin.lt_def.2 (by omega)) (Fin.lt_def.2 (by omega)) ⟨n₁, x₁, hx₁⟩ ⟨n₃, x₃, hx₃⟩

end Points

section Descent

open CrystalPoint

variable {k : Type u} [Field k] [CharZero k] {Y Y' : ClassicalPrestack k}
  (Φ : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory)
  (G : (Prestack.QCoh Y'.deRham : SSet.{u + 1}) _⦋0⦌)

/-- Along a map of points over fields, values in degree zero alone that are lines descend. -/
theorem values_of_arrow {w w' : CrystalPoint Y} (f : w ⟶ w') (hw : IsField w.alg)
    (hw' : IsField w'.alg)
    (hv : ∀ n : ℤ, n ≠ 0 → ∀ a, ((Prestack.valueTuple Y'.deRham G
      (dgPoint ((mapPoints Φ).obj w'))).obj a).toDGModule.HomologyVanishes n)
    (hl : ∀ x y : ((modules ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app
      (op ⦋0⦌) G)).obj w').module, y ≠ 0 → ∃ c : w'.alg, x = c • y) :
    (∀ a, ∀ n : ℤ, 0 < n → ((Prestack.valueTuple Y'.deRham G
      (dgPoint ((mapPoints Φ).obj w))).obj a).toDGModule.HomologyVanishes n) ∧
    ∀ x y : ((modules ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app
      (op ⦋0⦌) G)).obj w).module, y ≠ 0 → ∃ c : w.alg, x = c • y := by
  have h : ∀ n : ℤ, n ≠ 0 → ∀ a, ((Prestack.valueTuple Y'.deRham G
      (dgPoint ((mapPoints Φ).obj w))).obj a).toDGModule.HomologyVanishes n := fun n hn =>
    (forall_homologyVanishes_iff_of_fieldEdge G
      ((nerve.edgeMk ((mapPoints Φ).map f)).map (toDgPoints Y'))
      (algebra_dgPoint _) (algebra_dgPoint _) (isFieldAlgebra_resolvedObj _ hw)
      (isFieldAlgebra_resolvedObj _ hw') n).2 (hv n hn)
  have := hw'.nontrivial
  exact ⟨fun a n hn => h n hn.ne' a, exists_smul_eq_of_baseChange
    (isSemilinearBaseChange_transition _ f fun a n hn =>
      homologyVanishes_pullback_deRhamMap _ (h n hn.ne) a) hw hl⟩

end Descent

section Proper

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)

/-- Over every dg point of the unit locus over an algebraically closed field there is a point of
three steps over the same algebra, each step that point, with restrictions to the two bracketings
that an edge over the identity joins over the output, and moves that are tensor products on
homology at it and at the restriction. -/
def HasUnitTriples : Prop :=
  ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra S →
    ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex S →
    ∀ (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L],
      (CommAlgCat.of k L ≅
        (grassmannianGerbe k H X 0).p.obj (ClassicalPrestack.classicalPointAt y)) →
    ClassicalPrestack.classicalPointAt y ∈ UnitLocus.unitLocus k H X 0 →
    ∃ (a z b b' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ρz : SSet.Edge a z) (ρ : SSet.Edge a b) (ρ' : SSet.Edge a b') (j : SSet.Edge b' b)
      (t t' s : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋2⦌)
      (ha₀ : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation leftSteps).obj (partAtLevel toFinPtd leftSteps (i := 0) (l := 0)
          (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
      (ha₀' : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation rightSteps).obj (partAtLevel toFinPtd rightSteps (i := 0)
          (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
      (hb : (spaceOperations k H X).app _ b = ComposableArrows.mk₀
        ((SubOperation.toOperation leftSteps).obj (partAtLevel toFinPtd leftSteps (i := 1) (l := 1)
          (j := 2) le_rfl (Fin.le_last _) (0 : Fin 1))))
      (Y : RootedChainPoint.{u, u + 1} k H X),
      chainsOf a = ComposableArrows.mk₀ Y ∧
      algebrasOf a = algebraVertex S ∧
      (∀ i : Fin 3, IsStep i Y (deRhamPointObject _ y).obj.point) ∧
      algebrasOf ρz.edge = (DGAlgebra k).σ 0 (algebrasOf a) ∧
      IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
        leftSteps (0 : Fin 1) a b z ρ ρz t ∧
      IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
        rightSteps (0 : Fin 1) a b' z ρ' ρz t' ∧
      ((spaceOperations k H X).app _ s = ComposableArrows.mk₂
          (𝟙 (Translations.stepsOperation.{u} 1))
          (Hecke.toOutputPart (Translations.stepsOperation.{u} 1)) ∧
        algebrasOf s = (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 (algebrasOf a)) ∧
        (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 2 s = j.edge ∧
        (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 s =
          (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t' ∧
        (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 s =
          (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t) ∧
      (∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1)
          (0 : Fin 1) a ha₀).map (sectionAt F hF leftSteps))) i) ∧
      (∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1)
          (0 : Fin 1) a ha₀').map (sectionAt F hF rightSteps))) i) ∧
      ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2)
          (0 : Fin 1) b hb).map (sectionAt F hF leftSteps))) i

variable [CharZero k]
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

/-- **The values over algebraically closed fields at the unit are lines.** -/
theorem line_of_hasUnitTriples
    (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
    (hinert : ∀ (i : Fin 3) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
      ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
        ((levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
    (htriples : HasUnitTriples F hF)
    (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (hS : IsFieldAlgebra S)
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌)
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex S)
    (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]
    (e : CommAlgCat.of k L ≅
      (grassmannianGerbe k H X 0).p.obj (ClassicalPrestack.classicalPointAt y))
    (hu : ClassicalPrestack.classicalPointAt y ∈ UnitLocus.unitLocus k H X 0) :
    ∀ i, (∀ (q : ℤ) (x : ((Prestack.valueTuple _ (grassmannianRestriction M hM)
        y).toModuleTuple.obj i).homology q), x ≠ 0 → q = 0) ∧
      ∀ x : ((Prestack.valueTuple _ (grassmannianRestriction M hM)
        y).toModuleTuple.obj i).homology 0,
        x ≠ 0 → ∀ z, ∃ t : (Prestack.valueTuple _ (grassmannianRestriction M hM)
          y).toModuleTuple.alg.zeroHomology, t • x = z := by
  suffices key : ∀ (T : SemifreeTuple k),
      tupleOf (Prestack.sectionValue _ (grassmannianRestriction M hM) y) = T →
        ∀ i, IsLineAt T.toModuleTuple i from fun i => key _ (tupleOf_sectionValue _ _) i
  intro T hT i
  by_cases hzero : ∀ (q : ℤ) (x : (T.toModuleTuple.obj i).homology q), x = 0
  · exact ⟨fun q x hx => (hx (hzero q x)).elim, fun x hx => (hx (hzero 0 x)).elim⟩
  push Not at hzero
  obtain ⟨n, hn⟩ := hzero
  obtain ⟨a, z, b, b', ρz, ρ, ρ', j, t, t', s, ha₀, ha₀', hb, Y, hY, haS, hstep, hρz, ht, ht',
    ⟨hs, hsβ, hs₂, hs₁, hs₀⟩, G, G₁, G'⟩ := htriples S hS y hy L e hu
  have ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (stepsChain.{u} (p := 2))).obj (stepsWhole (p := 2))) :=
    ha₀.trans (congrArg _
      (toOperation_obj_eq whiskerLeft_bracketings.{u + 1}.1 rfl rfl rfl HEq.rfl))
  let P : PartPoint (spaceOperations k H X) (stepsChain.{u} (p := 2)) stepsWhole :=
    pointOf _ a ha
  have hP : P.val = a := val_pointOf ..
  let i' : Fin (vertexTuple
      (Prestack.sectionValue _ (grassmannianRestriction M hM) y)).index.card :=
    Fin.cast (congrArg (fun U : SemifreeTuple k => U.index.card) hT).symm i
  have hall : ∀ c, c ∈ (stepsWhole.{u} (p := 2)).leaves := fun c => SubOperation.mem_leaves.2 rfl
  have hall' : (stepsWhole.{u} (p := 2)).leaves = Finset.univ := Finset.eq_univ_of_forall hall
  have hleaf : ∀ m : Fin 3, ∃ q : Fin (vertexTuple ((sectionAt F hF
      (stepsChain.{u} (p := 2))).app _ P.point)).index.card, (q : ℕ) = m ∧
      ((IsLineAt (vertexTuple ((sectionAt F hF (stepsChain.{u} (p := 2))).app _ P.point)) q ↔
        IsLineAt T.toModuleTuple i) ∧
      ∃ x : ((vertexTuple ((sectionAt F hF (stepsChain.{u} (p := 2))).app _ P.point)).obj
        q).homology n, x ≠ 0) := fun m => by
    obtain ⟨c, hc⟩ := exists_leaf_eq (hall m)
    have hy' : (Prestack.dgPoints.algebra _).app _ y = algebrasOf P.val :=
      hy.trans (haS.symm.trans (congrArg algebrasOf hP.symm))
    have hY' : chainsOf P.val = ComposableArrows.mk₀ Y := (congrArg chainsOf hP).trans hY
    refine ⟨leafPosition (isCorrespondenceSection_sectionAt F hF _) P c,
      (val_orderEmbOfFin_leaves hall' c).symm.trans (congrArg Fin.val hc),
      (iff_of_isStep (Pr := fun v a => IsLineAt (vertexTuple v) a) m F hF hFM (hinert m)
        (fun e _ _ hi hq hA => isLineAt_iff_of_unary (levelEdgeMap e) hi
          (bijective_unaryClass_of_isQuasiIsoAt _ hi hq)
          (have := isIso_algHom_of_constant e hA; surjective_zeroHomologyMap _))
        P hY' hy' (hstep m) c hc i').trans (isLineAt_vertexTuple_iff hT rfl),
      exists_ne_zero_iff.2 fun hv => exists_ne_zero_iff.1 hn ?_⟩
    exact (homologyVanishes_vertexTuple_iff hT rfl n).1
      ((homologyVanishes_leaf_iff_of_isStep m F hF hFM (hinert m) P hY' hy' (hstep m) c hc i'
        n).1 hv)
  obtain ⟨p₁, h₁, -, x₁, hx₁⟩ := hleaf 0
  obtain ⟨p₂, h₂, hline, -⟩ := hleaf 1
  obtain ⟨p₃, h₃, -, x₃, hx₃⟩ := hleaf 2
  exact hline.1 (middle_line_of_point F hF hS a z b b' ρz ρ ρ' j t t' s ha₀ ha₀' hb ha haS hρz
    ht ht' hs hsβ hs₂ hs₁ hs₀ G G₁ G' h₁ h₂ h₃ hx₁ hx₃)

end Proper

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

/-- Lines at the unit over a point give values in degree zero alone and lines of elements. -/
theorem values_of_line (hH : HopfAlgebra.IsReductive k H)
    (w : CrystalPoint (CrystalPoint.schemePrestack X))
    (h : ∀ i, IsLineAt (Prestack.valueTuple _ (grassmannianRestriction M hM)
      (CrystalPoint.dgPoint (unitCrystalPoint hH w))).toModuleTuple i) :
    (∀ n : ℤ, n ≠ 0 → ∀ a, ((Prestack.valueTuple (pointsStack X (ULift.{u} (Fin 1))).deRham
      (unitCrystal hH M hM) (CrystalPoint.dgPoint ((CrystalPoint.mapPoints
        (CrystalPoint.constantTuple X (ULift.{u} (Fin 1)))).obj w))).obj
          a).toDGModule.HomologyVanishes n) ∧
    ∀ x y : ((CrystalPoint.modules ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
      (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))))).app (op ⦋0⦌)
        (unitCrystal hH M hM))).obj w).module, y ≠ 0 → ∃ c : w.alg, x = c • y :=
  ⟨fun _ hn => CrystalPoint.homologyVanishes_pullback_deRhamMap _
      (homologyVanishes_of_forall_eq_zero h hn),
    CrystalPoint.exists_smul_eq_of_valueTuple_eq _ w (valueTuple_unitSection hH M hM w) h⟩

/-- **The values at all field points of the pullback along the unit section.** -/
theorem fieldValues_unitSection_of_hasUnitTriples
    (hH : HopfAlgebra.IsReductive k H)
    (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
    (hinert : ∀ (i : Fin 3) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
      ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
        ((levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
    (htriples : HasUnitTriples F hF)
    (w : CrystalPoint (CrystalPoint.schemePrestack X)) (hw : IsField w.alg) :
    (∀ a, ∀ n : ℤ, 0 < n → ((Prestack.valueTuple (pointsStack X (ULift.{u} (Fin 1))).deRham
      (unitCrystal hH M hM) (CrystalPoint.dgPoint ((CrystalPoint.mapPoints
        (CrystalPoint.constantTuple X (ULift.{u} (Fin 1)))).obj w))).obj
          a).toDGModule.HomologyVanishes n) ∧
    ∀ x y : ((CrystalPoint.modules ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
      (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))))).app (op ⦋0⦌)
        (unitCrystal hH M hM))).obj w).module, y ≠ 0 → ∃ c : w.alg, x = c • y := by
  let := hw.toField
  let ι : w.alg ⟶ CommAlgCat.of k (AlgebraicClosure w.alg) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k w.alg (AlgebraicClosure w.alg))
  let w' := w.pushforward ι
  have hw' : IsField w'.alg := Field.toIsField (AlgebraicClosure w.alg)
  have e : CommAlgCat.of k (AlgebraicClosure w.alg) ≅ (grassmannianGerbe k H X 0).p.obj
      (ClassicalPrestack.classicalPointAt (CrystalPoint.dgPoint (unitCrystalPoint hH w'))) :=
    CommAlgCat.isoMk ((Ideal.quotientEquivAlgOfEq k
      (nilradical_eq_zero (AlgebraicClosure w.alg))).trans
      (AlgEquiv.quotientBot k (AlgebraicClosure w.alg))).symm ≪≫
      ((resolvedReductionIso k).app w'.alg).symm ≪≫
        eqToIso (unitCrystalPoint hH w').p_pt.symm ≪≫
          eqToIso (congrArg _ (CrystalPoint.classicalPointAt_dgPoint _).symm)
  have h := line_of_hasUnitTriples F hF (hM := hM) hFM hinert htriples _
    (CrystalPoint.isFieldAlgebra_resolvedObj (unitCrystalPoint hH w') hw')
    (CrystalPoint.dgPoint (unitCrystalPoint hH w'))
    (CrystalPoint.algebra_dgPoint (unitCrystalPoint hH w')) (AlgebraicClosure w.alg) e (by
      rw [CrystalPoint.classicalPointAt_dgPoint]
      exact UnitSection.unitSection_mem_unitLocus hH _)
  obtain ⟨hv, hl⟩ := values_of_line hH w' h
  exact values_of_arrow (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))) (unitCrystal hH M hM)
    (w := w) (w' := w') (w.toPushforward ι) hw hw' hv hl

end LanglandsTheory.UnitAssociative

end
