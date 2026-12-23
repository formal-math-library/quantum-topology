/-
Objects of the Satake category split by the parity of their Schubert varieties.
-/
import Canon.Lemmas.CategoryTheory.StableSystem.ExtendHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsSatake.Fibre.ParityLocus
import Canon.Lemmas.LanglandsSatake.Fibre.SupportSplitting
import Canon.Lemmas.LanglandsSatake.InvariantAlong.SatakeAbelian

/-!
# The parity splitting of the Satake category

The Schubert varieties of the two parities of `⟨2ρ, l⟩` form disjoint closed sets, so at a level
every object is the sum of a part on one and a part on the other. The inclusions of levels keep
the two sets, so every object of the Satake category is the sum of two objects of pure parity,
between which there are no maps.

## Main results

* `LanglandsSatake.IsParitySystem`: living on the Schubert varieties of one parity.
* `LanglandsSatake.exists_parity_splitting_level`: the splitting at a level.
* `LanglandsSatake.exists_parity_splitting`: the splitting in the category.
* `LanglandsSatake.eq_zero_of_isParitySystem`: no maps between the parities.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
open LanglandsStatement (MatrixRealisation)
open CategoryTheory.StableSystemCat

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient sectionsAlgebra

/-- One step of a compatible family: a factorisation pushes forward. -/
theorem factor_step {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X X' Y : C} {Z Z' : D}
    {g : X ⟶ X'} {r : X ⟶ Y} {i : Y ⟶ X'} (h : g = r ≫ i) {s : F.obj X ≅ Z} {s' : F.obj X' ≅ Z'}
    {g' : Z ⟶ Z'} (hc : F.map g ≫ s'.hom = s.hom ≫ g') :
    g' = (s.inv ≫ F.map r) ≫ F.map i ≫ s'.hom := by
  rw [Category.assoc, ← F.map_comp_assoc, ← h, hc, Iso.inv_hom_id_assoc]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

private theorem zmod_two_cases : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide

/-- A module at a level lives on the Schubert varieties of parity `e`. -/
def IsParityModule (N : ℕ) (e : ZMod 2) :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :=
  fun M => ∀ V : (ρ.latticeAmbient N k).left.Opens,
    Disjoint (V : Set (ρ.latticeAmbient N k).left) (parityLocus P ρ N e) → IsZeroOn M V

/-- An object of the Satake category lives, from some level on, on the Schubert varieties of
parity `e`. -/
def IsParitySystem (e : ZMod 2) : ObjectProperty (ρ.SatakeCategory P) :=
  fun A => ∃ m, ∀ n, m ≤ n → IsParityModule P ρ n e (StableSystem.obj A.obj n)

/-- The direct image in the next level keeps the parity. -/
theorem IsParityModule.pushforward {N : ℕ} {e : ZMod 2}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (h : IsParityModule P ρ N e M) :
    IsParityModule P ρ (N + 1) e ((pushforwardDModule (ρ.ambientInclusion N k)).obj M) := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  exact fun V hV => (isZeroOn_pushforwardDModule_iff _ M).2
    (h _ (disjoint_preimage_parityLocus P ρ N e hV))

omit [CharZero k] in
/-- A module through which the identity factors inherits the parity. -/
theorem IsParityModule.of_retract {N : ℕ} {e : ZMod 2}
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (h : IsParityModule P ρ N e M) (i : M' ⟶ M) (r : M ⟶ M') (hir : i ≫ r = 𝟙 M') :
    IsParityModule P ρ N e M' := fun V hV W hW => by
  have := h V hV W hW
  refine ⟨fun x y => ?_⟩
  have hl : ∀ z : DSections M' W, (r.val.app (.op W)).hom ((i.val.app (.op W)).hom z) = z :=
    fun z => congrArg (fun q : M' ⟶ M' => (q.val.app (.op W)).hom z) hir
  exact (hl x).symm.trans ((congrArg (r.val.app (.op W)).hom (this.elim _ _)).trans (hl y))

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
include hG

/-- **The splitting at a level.** -/
theorem exists_parity_splitting_level {N : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsSatakeModule P N M) :
    ∃ (Y : ZMod 2 → SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
      (i : ∀ e, Y e ⟶ M) (r : ∀ e, M ⟶ Y e),
      (∀ e, i e ≫ r e = 𝟙 (Y e)) ∧ r 0 ≫ i 0 + r 1 ≫ i 1 = 𝟙 M ∧
      ∀ e, IsParityModule P ρ N e (Y e) := by
  obtain ⟨S, hS⟩ := hM.2.1
  let W : ZMod 2 → (ρ.latticeAmbient N k).left.Opens := fun e =>
    ⟨(parityLocus P ρ N e)ᶜ, (isClosed_parityLocus P ρ hG N e).isOpen_compl⟩
  have hcov : W 1 ⊔ W 0 = ⊤ := by
    ext x
    simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
    by_contra h
    obtain ⟨h1, h0⟩ := not_or.1 h
    exact Set.disjoint_left.1 (disjoint_parityLocus P ρ hG N (show (1 : ZMod 2) ≠ 0 by decide))
      (not_not.1 h1) (not_not.1 h0)
  have h : ∀ V : (ρ.latticeAmbient N k).left.Opens, V ≤ W 1 ⊓ W 0 →
      Subsingleton (M.val.obj (.op V)) := by
    intro V hV
    refine hS V (Set.disjoint_left.2 fun x hx hxu => ?_) V le_rfl
    obtain ⟨l, -, hxl⟩ := Set.mem_iUnion₂.1 hxu
    obtain ⟨e, he⟩ := exists_schubertVariety_subset_parityLocus P ρ hG N l
    obtain rfl | rfl := zmod_two_cases e
    · exact (hV hx).2 (he hxl)
    · exact (hV hx).1 (he hxl)
  obtain ⟨Y, Y', i, r, i', r', hir, hir', hsum, hY, hY'⟩ := exists_splitting_of_cover hcov h
  refine ⟨![Y, Y'], Fin.cons i (Fin.cons i' fun e => e.elim0),
    Fin.cons r (Fin.cons r' fun e => e.elim0), ?_, hsum, ?_⟩
  · intro e
    obtain rfl | rfl := zmod_two_cases e
    · exact hir
    · exact hir'
  · intro e V hV W' hW'
    obtain rfl | rfl := zmod_two_cases e
    · exact hY W' fun x hx hx' => Set.disjoint_left.1 hV (hW' hx) hx'
    · exact hY' W' fun x hx hx' => Set.disjoint_left.1 hV (hW' hx) hx'

omit [ConnectedSpace (PrimeSpectrum H)] hG in
/-- A compatible family that at a level factors through a module of one parity does so at all
higher levels. -/
theorem exists_factor_of_le {A : ρ.SatakeCategory P} {n : ℕ} (hA : StableSystem.start A.obj ≤ n)
    {f : StableSystem.compatibleFamilies k A.obj A.obj}
    (hf : StableSystem.CompatibleFrom A.obj A.obj n f.1) {e : ZMod 2}
    (h : ∃ Y, IsParityModule P ρ n e Y ∧ ∃ (r : _ ⟶ Y) (i : Y ⟶ _), f.1 n = r ≫ i)
    {j : ℕ} (hj : n ≤ j) :
    ∃ Y, IsParityModule P ρ j e Y ∧ ∃ (r : _ ⟶ Y) (i : Y ⟶ _), f.1 j = r ≫ i := by
  induction hj with
  | refl => exact h
  | @step j hj ih =>
    obtain ⟨Y, hY, r, i, hri⟩ := ih
    have hs : StableSystem.start A.obj ≤ j := hA.trans hj
    let F := (fun n => pushforwardDModule (ρ.ambientInclusion n k)) j
    refine ⟨F.obj Y, hY.pushforward, (StableSystem.iso A.obj j hs).inv ≫ F.map r,
      F.map i ≫ (StableSystem.iso A.obj j hs).hom, ?_⟩
    exact factor_step F hri (hf j hj hs hs)

/-- **The splitting in the Satake category.** -/
theorem exists_parity_splitting (A : ρ.SatakeCategory P) :
    ∃ (Y : ZMod 2 → ρ.SatakeCategory P) (i : ∀ e, Y e ⟶ A) (r : ∀ e, A ⟶ Y e),
      (∀ e, i e ≫ r e = 𝟙 (Y e)) ∧ ∑ e, r e ≫ i e = 𝟙 A ∧
      ∀ e, IsParitySystem P ρ e (Y e) := by
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨hnm, hne, hfp, _, _⟩ := abelian_axioms_satakeCategory ρ P
  let _ : Abelian (ρ.SatakeCategory P) :=
    { toIsNormalMonoCategory := hnm
      toIsNormalEpiCategory := hne
      has_finite_products := hfp }
  obtain ⟨a, ha⟩ := A.property
  let n := max a (StableSystem.start A.obj)
  have hn : StableSystem.start A.obj ≤ n := le_max_right _ _
  obtain ⟨Y, i, r, hir, hsum, hY⟩ := exists_parity_splitting_level P ρ hG (ha n (le_max_left _ _))
  let E : ZMod 2 → (A ⟶ A) := fun e =>
    ObjectProperty.homMk (extendHom (R := k) hn hn (r e ≫ i e))
  have hidem : ∀ e, E e ≫ E e = E e := fun e => ObjectProperty.hom_ext _ (by
    change extendHom (R := k) hn hn _ ≫ extendHom (R := k) hn hn _ = extendHom (R := k) hn hn _
    rw [extendHom_comp, Category.assoc, reassoc_of% hir e])
  have htot : E 0 + E 1 = 𝟙 A := ObjectProperty.hom_ext _ (by
    change extendHom (R := k) hn hn _ + extendHom (R := k) hn hn _ = 𝟙 A.obj
    rw [← map_add, hsum, extendHom_id])
  choose Z u v huv hvu using fun e => IsIdempotentComplete.idempotents_split A (E e) (hidem e)
  refine ⟨Z, u, v, huv, ?_, fun e => ?_⟩
  · rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide),
      hvu, hvu, htot]
  · obtain ⟨fu, hfu⟩ := exists_germ_eq (u e).hom
    obtain ⟨fv, hfv⟩ := exists_germ_eq (v e).hom
    obtain ⟨g, hgn, hgc⟩ := exists_germ_extend (R := k) hn hn (r e ≫ i e)
    have hEg : germ g = (E e).hom := (germ_eq_extendHom hn hn hgc).trans (by rw [hgn]; rfl)
    have h1 : germ fu ≫ germ fv = 𝟙 (Z e).obj := by
      rw [hfu, hfv]; exact congrArg (fun q => q.hom) (huv e)
    have h2 : germ fv ≫ germ fu = germ g := by
      rw [hfu, hfv, hEg]; exact congrArg (fun q => q.hom) (hvu e)
    obtain ⟨m1, hm1⟩ := StableSystem.Hom.mk_eq_mk.1 h1
    obtain ⟨m2, hm2⟩ := StableSystem.Hom.mk_eq_mk.1 h2
    refine ⟨m1 + m2 + n, fun j hj => ?_⟩
    obtain ⟨T, hT, p, q, hpq⟩ := exists_factor_of_le P ρ hn hgc
      ⟨_, hY e, r e, i e, hgn⟩ (j := j) (by omega)
    have hu : fu.1 j ≫ fv.1 j = 𝟙 _ := hm1 j (by omega)
    have hv : fv.1 j ≫ fu.1 j = g.1 j := hm2 j (by omega)
    refine hT.of_retract P ρ (fu.1 j ≫ p) (q ≫ fv.1 j) ?_
    rw [Category.assoc, ← Category.assoc p, ← hpq, ← hv]
    simp only [Category.assoc, hu, Category.comp_id]

/-- There are no maps between objects of different parity. -/
theorem eq_zero_of_isParitySystem {e e' : ZMod 2} (hne : e ≠ e') {A B : ρ.SatakeCategory P}
    (hA : IsParitySystem P ρ e A) (hB : IsParitySystem P ρ e' B) (f : A ⟶ B) : f = 0 := by
  obtain ⟨φ, hφ⟩ := exists_germ_eq f.hom
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ObjectProperty.hom_ext _ (hφ.symm.trans (germ_hom_eq_zero_iff.2 ⟨a + b, fun n hn => ?_⟩))
  refine eq_zero_of_isZeroOn_sup
    (W := (⟨(parityLocus P ρ n e')ᶜ, (isClosed_parityLocus P ρ hG n e').isOpen_compl⟩ :
      (ρ.latticeAmbient n k).left.Opens))
    (W' := ⟨(parityLocus P ρ n e)ᶜ, (isClosed_parityLocus P ρ hG n e).isOpen_compl⟩) ?_
    (fun V hV => ha n (by omega) V (Set.disjoint_left.2 fun x hx => hV hx) V le_rfl)
    (fun V hV => hb n (by omega) V (Set.disjoint_left.2 fun x hx => hV hx) V le_rfl) _
  ext x
  simp only [Opens.coe_sup, Opens.coe_top, Set.mem_union, Set.mem_univ, iff_true]
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  exact Set.disjoint_left.1 (disjoint_parityLocus P ρ hG n hne) (not_not.1 h2) (not_not.1 h1)

end LanglandsSatake

end
