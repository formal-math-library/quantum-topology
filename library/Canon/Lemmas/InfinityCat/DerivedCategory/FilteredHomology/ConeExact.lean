import Canon.Lemmas.InfinityCat.DerivedCategory.FilteredHomology.Coefficient
import Canon.Lemmas.InfinityCat.DerivedCategory.FilteredHomology.FiniteSupport
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Coefficient homology of simplicial sets with cones on finite subcomplexes

If every finite simplicial subset of `S` is the base of a cone in `S` then a coefficient system
on `S` inverting the maps that keep the first vertex has no homology in positive degrees, with
values in a Grothendieck abelian category: appending the apex contracts the complex on each
finite piece.

## Main results

* `InfinityCat.FilteredHomology.exactAt_faceComplex`
* `InfinityCat.FilteredHomology.exactAt_normalizedComplex`
-/

universe w t v u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

namespace InfinityCat.FilteredHomology

variable (S : SSet.{t})

/-- Every finite simplicial subset is the base of a cone: each of its simplices is the last face
of a simplex one dimension higher, compatibly with the other faces. -/
def HasFiniteCones : Prop :=
  ∀ L : S.Subcomplex, SSet.Finite (L : SSet.{t}) →
    ∃ c : ∀ n, L.obj (op ⦋n⦌) → S _⦋n + 1⦌,
      (∀ n x, S.δ (Fin.last (n + 1)) (c n x) = x.1) ∧
        ∀ n (i : Fin (n + 2)) (x : L.obj (op ⦋n + 1⦌)),
          S.δ i.castSucc (c (n + 1) x) = c n ⟨S.δ i x.1, L.map (SimplexCategory.δ i).op x.2⟩

variable {S} {A : Type u} [Category.{v} A] {G : S.Elements ⥤ A}
  [∀ X, HasColimitsOfShape (Discrete (S.obj X)) A]

section Contraction

variable [Preadditive A] (hG : InvertsInitial G) {L : S.Subcomplex}
  {c : ∀ n, L.obj (op ⦋n⦌) → S _⦋n + 1⦌}
  (hlast : ∀ n x, S.δ (Fin.last (n + 1)) (c n x) = x.1)

/-- The last face of a coned simplex, in the category of simplices. -/
def coneLastFace {n : ℕ} (x : L.obj (op ⦋n⦌)) :
    S.elementsMk (op ⦋n + 1⦌) (c n x) ⟶ S.elementsMk (op ⦋n⦌) x.1 :=
  CategoryOfElements.homMk _ _ (SimplexCategory.δ (Fin.last (n + 1))).op (hlast n x)

omit [∀ X, HasColimitsOfShape (Discrete (S.obj X)) A] [Preadditive A] in
include hG in
lemma isIso_map_coneLastFace {n : ℕ} (x : L.obj (op ⦋n⦌)) :
    IsIso (G.map (coneLastFace hlast x)) :=
  hG _ (Fin.succAbove_ne_zero_zero (Fin.last_pos.ne'))

open scoped Classical in
/-- Appending the apex, on the simplices of the base. -/
noncomputable def coneShift (n : ℕ) :
    (replacement G) _⦋n⦌ ⟶ (replacement G) _⦋n + 1⦌ :=
  Sigma.desc fun x ↦ if hx : x ∈ L.obj (op ⦋n⦌) then
    haveI := isIso_map_coneLastFace hG hlast ⟨x, hx⟩
    inv (G.map (coneLastFace hlast ⟨x, hx⟩)) ≫ summand G (c n ⟨x, hx⟩) else 0

lemma summand_coneShift {n : ℕ} (x : L.obj (op ⦋n⦌)) :
    haveI := isIso_map_coneLastFace hG hlast x
    summand G x.1 ≫ coneShift hG hlast n =
      inv (G.map (coneLastFace hlast x)) ≫ summand G (c n x) :=
  (Sigma.ι_desc _ _).trans (dif_pos x.2)

lemma summand_coneShift_δ_last {n : ℕ} (x : L.obj (op ⦋n⦌)) :
    summand G x.1 ≫ coneShift hG hlast n ≫ (replacement G).δ (Fin.last (n + 1)) =
      summand G x.1 := by
  have := isIso_map_coneLastFace hG hlast x
  rw [reassoc_of% (summand_coneShift hG hlast x)]
  exact (congrArg (inv (G.map (coneLastFace hlast x)) ≫ ·)
    (summand_map G (coneLastFace hlast x))).trans (IsIso.inv_hom_id_assoc _ _)

lemma summand_coneShift_δ (hface : ∀ n (i : Fin (n + 2)) (x : L.obj (op ⦋n + 1⦌)),
      S.δ i.castSucc (c (n + 1) x) = c n ⟨S.δ i x.1, L.map (SimplexCategory.δ i).op x.2⟩)
    {n : ℕ} (i : Fin (n + 2)) (x : L.obj (op ⦋n + 1⦌)) :
    summand G x.1 ≫ coneShift hG hlast (n + 1) ≫ (replacement G).δ i.castSucc =
      summand G x.1 ≫ (replacement G).δ i ≫ coneShift hG hlast n := by
  let y : L.obj (op ⦋n⦌) := ⟨S.δ i x.1, L.map (SimplexCategory.δ i).op x.2⟩
  have := isIso_map_coneLastFace hG hlast x
  have := isIso_map_coneLastFace hG hlast y
  let a : S.elementsMk (op ⦋n + 1 + 1⦌) (c (n + 1) x) ⟶ S.elementsMk (op ⦋n + 1⦌) (c n y) :=
    CategoryOfElements.homMk _ _ (SimplexCategory.δ i.castSucc).op (hface n i x)
  let b : S.elementsMk (op ⦋n + 1⦌) x.1 ⟶ S.elementsMk (op ⦋n⦌) y.1 :=
    CategoryOfElements.homMk _ _ (SimplexCategory.δ i).op rfl
  have hsq : coneLastFace hlast x ≫ b = a ≫ coneLastFace hlast y := by
    refine CategoryOfElements.ext _ _ _ (Quiver.Hom.unop_inj ?_)
    exact SimplexCategory.δ_comp_δ (Fin.le_last i)
  rw [reassoc_of% (summand_coneShift hG hlast x), ← Category.assoc (summand G x.1)]
  erw [summand_map G a, summand_map G b]
  have h2 : G.map a ≫ G.map (coneLastFace hlast y) = G.map (coneLastFace hlast x) ≫ G.map b := by
    rw [← G.map_comp, ← G.map_comp, hsq]
  rw [Category.assoc, summand_coneShift hG hlast y, IsIso.inv_comp_eq, ← reassoc_of% h2,
    IsIso.hom_inv_id_assoc]

lemma summand_coneShift_objD (hface : ∀ n (i : Fin (n + 2)) (x : L.obj (op ⦋n + 1⦌)),
      S.δ i.castSucc (c (n + 1) x) = c n ⟨S.δ i x.1, L.map (SimplexCategory.δ i).op x.2⟩)
    {n : ℕ} (x : L.obj (op ⦋n + 1⦌)) :
    summand G x.1 ≫ coneShift hG hlast (n + 1) ≫
        AlternatingFaceMapComplex.objD (replacement G) (n + 1) =
      summand G x.1 ≫ AlternatingFaceMapComplex.objD (replacement G) n ≫ coneShift hG hlast n +
        (-1 : ℤ) ^ (n + 2) • summand G x.1 := by
  simp only [AlternatingFaceMapComplex.objD, Fin.sum_univ_castSucc (n := n + 2),
    Preadditive.comp_add, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Fin.val_castSucc, Fin.val_last, summand_coneShift_δ_last]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [summand_coneShift_δ hG hlast hface]

end Contraction

variable [Abelian A] [IsGrothendieckAbelian.{w} A] [∀ n, Small.{w} (S _⦋n⦌)]

/-- With cones on finite subcomplexes the replacement has no homology in positive degrees. -/
theorem exactAt_faceComplex (hG : InvertsInitial G) (hS : HasFiniteCones S) (n : ℕ) :
    (faceComplex G).ExactAt (n + 1) := by
  rw [(faceComplex G).exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)]
  refine ShortComplex.exact_of_forall_finset (I := S _⦋n + 1⦌) _
    (coproductIsCoproduct fun x : S _⦋n + 1⦌ ↦ G.obj (S.elementsMk (op ⦋n + 1⦌) x))
    fun s Z z hz ↦ ?_
  let L : S.Subcomplex := ⨆ x : s, SSet.Subcomplex.ofSimplex x.1
  have hL : SSet.Finite (L : SSet.{t}) := (SSet.finite_iSup_iff _).2 fun x ↦ by
    rw [show SSet.Subcomplex.ofSimplex x.1 =
        SSet.Subcomplex.range (SSet.yonedaEquiv.symm x.1) by
      rw [SSet.Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]]
    infer_instance
  obtain ⟨c, hlast, hface⟩ := hS L hL
  have hmem : ∀ x : s, x.1 ∈ L.obj (op ⦋n + 1⦌) := fun x ↦
    le_iSup (fun x : s ↦ SSet.Subcomplex.ofSimplex x.1) x _ (SSet.Subcomplex.mem_ofSimplex_obj _)
  refine ⟨Z, 𝟙 Z, inferInstance,
    (-1 : ℤ) ^ (n + 2) • (∑ i : s, z i ≫ summand G i.1) ≫ coneShift hG hlast (n + 1), ?_⟩
  have hd : ∀ m, (faceComplex G).d (m + 1) m = AlternatingFaceMapComplex.objD (replacement G) m :=
    AlternatingFaceMapComplex.obj_d_eq _
  have hz' : (∑ i : s, z i ≫ summand G i.1) ≫
      AlternatingFaceMapComplex.objD (replacement G) n = 0 := by
    rw [← hd n]
    exact hz
  have hcone : ((∑ i : s, z i ≫ summand G i.1) ≫ coneShift hG hlast (n + 1)) ≫
      AlternatingFaceMapComplex.objD (replacement G) (n + 1) =
        (-1 : ℤ) ^ (n + 2) • ∑ i : s, z i ≫ summand G i.1 := by
    have hx : ∀ i : s, ((z i ≫ summand G i.1) ≫ coneShift hG hlast (n + 1)) ≫
          AlternatingFaceMapComplex.objD (replacement G) (n + 1) =
        ((z i ≫ summand G i.1) ≫ AlternatingFaceMapComplex.objD (replacement G) n) ≫
            coneShift hG hlast n + (-1 : ℤ) ^ (n + 2) • (z i ≫ summand G i.1) := fun i ↦ by
      simp only [Category.assoc, summand_coneShift_objD hG hlast hface ⟨i.1, hmem i⟩,
        Preadditive.comp_add, Preadditive.comp_zsmul]
    rw [Preadditive.sum_comp, Preadditive.sum_comp, Finset.sum_congr rfl fun i _ ↦ hx i,
      Finset.sum_add_distrib, ← Preadditive.sum_comp, ← Preadditive.sum_comp, hz', zero_comp,
      zero_add, Finset.smul_sum]
  refine (Category.id_comp _).trans (Eq.symm ?_)
  change ((-1 : ℤ) ^ (n + 2) • (∑ i : s, z i ≫ summand G i.1) ≫ coneShift hG hlast (n + 1)) ≫
      (faceComplex G).d (n + 1 + 1) (n + 1) = ∑ i : s, z i ≫ summand G i.1
  rw [hd (n + 1), Preadditive.zsmul_comp]
  erw [hcone]
  rw [← mul_zsmul, ← mul_pow]
  norm_num

variable [∀ m, HasColimitsOfShape (Discrete (S.nonDegenerate m)) A]

/-- With cones on finite subcomplexes the normalised complex has no homology in positive
degrees. -/
theorem exactAt_normalizedComplex (hG : InvertsInitial G) (hS : HasFiniteCones S) (n : ℕ) :
    (normalizedComplex hG).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  let r := (normalizedRetract hG).map
    (HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) (n + 1))
  rw [IsZero.iff_id_eq_zero]
  exact r.retract.symm.trans ((congrArg (· ≫ r.r)
    ((exactAt_faceComplex hG hS n).isZero_homology.eq_zero_of_tgt r.i)).trans zero_comp)

end InfinityCat.FilteredHomology
