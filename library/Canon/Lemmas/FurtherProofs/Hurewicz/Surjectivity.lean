/-
The Hurewicz theorem: homology classes are classes of spheres.
-/
import Canon.Lemmas.FurtherProofs.Hurewicz.Deformation
import Canon.Lemmas.FurtherProofs.Hurewicz.SimplexClass
import Canon.Lemmas.FurtherProofs.Hurewicz.Spheres
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Tactic.Module

/-!
# The Hurewicz theorem, surjectivity

Let `K` be a Kan complex in which the boundaries of simplices of dimension at most `n + 1` can be
filled.  Every class in the homology of `K` in degree `n + 1` is the class of a sphere at a given
vertex, and a simplex of dimension `n + 1` can be changed, with the same boundary, by every such
class.
-/

open CategoryTheory Simplicial Hurewicz

namespace CoherentPoint

variable {K : SSet.{0}} {n : ℕ}

/-- A sum with three terms at the beginning. -/
theorem sum_eq_of_three {G : Type*} [AddCommGroup G] (F : Fin (n + 3) → G)
    (hF : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ ⟨2, by lia⟩ → F i = 0) :
    ∑ i, F i = F 0 + F 1 + F ⟨2, by lia⟩ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero,
    ← add_assoc]
  · rfl
  · intro i _
    refine hF _ (Fin.succ_ne_zero _) (fun h => ?_) fun h => ?_
    · exact Fin.succ_ne_zero _ (Fin.succ_injective _ h)
    · exact Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ h))

/-- For a simplex with spheres as faces, the classes of the faces relative to the constant simplex
have alternating sum zero. -/
theorem sum_simplexClass_sub (v : K _⦋0⦌) (z : K _⦋n + 1⦌) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (simplexClass (K.δ i z) - simplexClass (constSimplex v n)) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  have h := sum_simplexClass (constSimplex v (n + 1))
  simp only [δ_constSimplex] at h
  rw [sum_simplexClass, h, sub_zero]

/-- The identity of the complex is homotopic to a map that takes the simplices of dimension `n + 1`
to spheres at a given vertex. -/
theorem exists_spherical [SSet.KanComplex K]
    (hK : ∀ m ≤ n + 1, ∀ f : (∂Δ[m] : SSet.{0}) ⟶ K, ∃ g : Δ[m] ⟶ K, ∂Δ[m].ι ≫ g = f)
    (v : K _⦋0⦌) : ∃ r : K ⟶ K, Nonempty (SSet.Homotopy (𝟙 K) r) ∧
      ∀ (y : K _⦋n + 1⦌) (i : Fin (n + 2)), K.δ i (r.app _ y) = constSimplex v n := by
  obtain ⟨r, hr, h⟩ := exists_deformation (d := n + 1) (fun m hm => hK m (by lia)) v
  refine ⟨r, hr, fun y i => ?_⟩
  rw [← SSet.δ_naturality_apply]
  exact h n (by lia) _

/-- The differences of the classes of spheres at a vertex and of the constant simplex form a
subgroup of the chains modulo boundaries. -/
noncomputable def sphereClasses [SSet.KanComplex K] (v : K _⦋0⦌) (n : ℕ) :
    AddSubgroup ((K.chainComplex (AddCommGrpCat.of ℤ)).opcycles (n + 1)) where
  carrier := {x | ∃ p : Sphere v n, x = simplexClass p.1 - simplexClass (constSimplex v (n + 1))}
  zero_mem' := ⟨⟨constSimplex v (n + 1), δ_constSimplex v⟩, (sub_self _).symm⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    obtain ⟨s, z, hs, hz⟩ := exists_simplex_of_spheres 1 fun i : Fin (n + 3) =>
      if i = 0 then p else if i = ⟨2, by lia⟩ then q else
        (⟨constSimplex v (n + 1), δ_constSimplex v⟩ : Sphere v n)
    have h := sum_simplexClass_sub v z
    have h1 : (⟨2, by lia⟩ : Fin (n + 3)) ≠ 1 := by simp [Fin.ext_iff]
    have h2 : (⟨2, by lia⟩ : Fin (n + 3)) ≠ 0 := by simp [Fin.ext_iff]
    rw [sum_eq_of_three _ fun i h0 h1 h2 => by
      rw [hz i h1, if_neg h0, if_neg h2, sub_self, smul_zero], hs, hz 0 Fin.zero_ne_one, hz _ h1,
      if_pos rfl, if_neg h2, if_pos rfl] at h
    refine ⟨s, sub_eq_zero.1 (Eq.trans ?_ h)⟩
    simp
    module
  neg_mem' := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨s, z, hs, hz⟩ := exists_simplex_of_spheres 0 fun i : Fin (n + 3) =>
      if i = ⟨2, by lia⟩ then p else
        (⟨constSimplex v (n + 1), δ_constSimplex v⟩ : Sphere v n)
    have h := sum_simplexClass_sub v z
    have h1 : (⟨2, by lia⟩ : Fin (n + 3)) ≠ 1 := by simp [Fin.ext_iff]
    have h2 : (⟨2, by lia⟩ : Fin (n + 3)) ≠ 0 := by simp [Fin.ext_iff]
    rw [sum_eq_of_three _ fun i h0 h1 h2 => by
      rw [hz i h0, if_neg h2, sub_self, smul_zero], hs, hz 1 Fin.zero_ne_one.symm, hz _ h2,
      if_neg h1.symm, if_pos rfl] at h
    refine ⟨s, (sub_eq_zero.1 (Eq.trans ?_ h)).symm⟩
    simp
    module

/-- The alternating sum of the classes of the faces of a constant simplex, without the first. -/
theorem sum_simplexClass_constSimplex (v : K _⦋0⦌) (n : ℕ) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexClass (constSimplex v (n + 1)) =
      simplexClass (constSimplex v (n + 1)) := by
  have h := sum_simplexClass (constSimplex v (n + 2))
  simp only [δ_constSimplex] at h
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg] at h
  exact (sub_eq_zero.1 h).symm

/-- **The Hurewicz theorem, surjectivity**: every class in the homology in degree `n + 1` is the
class of a sphere at a given vertex. -/
theorem homologyι_mem_sphereClasses [SSet.KanComplex K]
    (hK : ∀ m ≤ n + 1, ∀ f : (∂Δ[m] : SSet.{0}) ⟶ K, ∃ g : Δ[m] ⟶ K, ∂Δ[m].ι ≫ g = f)
    (v : K _⦋0⦌) (h : (K.homology (AddCommGrpCat.of ℤ) (n + 1) : AddCommGrpCat.{0})) :
    (K.chainComplex (AddCommGrpCat.of ℤ)).homologyι (n + 1) h ∈ sphereClasses v n := by
  obtain ⟨r, ⟨H⟩, hr⟩ := exists_spherical hK v
  have h1 : (K.chainComplex (AddCommGrpCat.of ℤ)).homologyι (n + 1) h =
      HomologicalComplex.opcyclesMap (SSet.chainComplexMap r (AddCommGrpCat.of ℤ)) (n + 1)
        ((K.chainComplex (AddCommGrpCat.of ℤ)).homologyι (n + 1) h) := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (HomologicalComplex.homologyι_naturality
      (SSet.chainComplexMap r (AddCommGrpCat.of ℤ)) (n + 1)) h)
    have hr' := H.congr_homologyMap (AddCommGrpCat.of ℤ) (n + 1)
    rw [SSet.homologyMap_id] at hr'
    exact congrArg ((K.chainComplex (AddCommGrpCat.of ℤ)).homologyι (n + 1))
      (ConcreteCategory.congr_hom hr' h)
  let q := QuotientAddGroup.mk' (sphereClasses v n)
  obtain ⟨ε, hε⟩ := exists_chain_hom (K := K) (n := n)
    fun _ => q (simplexClass (constSimplex v (n + 1)))
  have h2 : q.comp (HomologicalComplex.opcyclesMap
      (SSet.chainComplexMap r (AddCommGrpCat.of ℤ)) (n + 1)).hom =
      ε.hom.comp ((K.chainComplex (AddCommGrpCat.of ℤ)).fromOpcycles (n + 1) n).hom := by
    refine opcycles_hom_ext fun y => ?_
    have e1 : q (simplexClass (r.app _ y)) = q (simplexClass (constSimplex v (n + 1))) :=
      QuotientAddGroup.eq_iff_sub_mem.2 ⟨⟨r.app _ y, hr y⟩, rfl⟩
    refine ((congrArg q (opcyclesMap_simplexClass r y)).trans e1).trans ?_
    refine Eq.trans ?_ (congrArg ε (fromOpcycles_simplexClass y)).symm
    rw [map_sum, ← sum_simplexClass_constSimplex, map_sum]
    simp only [map_zsmul, chain_hom_apply hε]
  rw [← QuotientAddGroup.eq_zero_iff, h1]
  refine (DFunLike.congr_fun h2 _).trans ?_
  exact (congrArg ε (fromOpcycles_homologyι h)).trans (map_zero _)

/-- A simplex **can be changed** if every homology class is the difference of its class and of the
class of a simplex with the same boundary. -/
def CanBeChanged (y : K _⦋n + 1⦌) : Prop :=
  ∀ h : (K.homology (AddCommGrpCat.of ℤ) (n + 1) : AddCommGrpCat.{0}),
    ∃ y' : K _⦋n + 1⦌, (∀ i, K.δ i y' = K.δ i y) ∧ simplexClass y' = simplexClass y +
      (K.chainComplex (AddCommGrpCat.of ℤ)).homologyι (n + 1) h

/-- If a face of a simplex can be changed, so can every other face. -/
theorem CanBeChanged.face [SSet.KanComplex K] (z : K _⦋n + 2⦌) {j k : Fin (n + 3)} (hjk : j ≠ k)
    (hk : CanBeChanged (K.δ k z)) : CanBeChanged (K.δ j z) := by
  intro h
  obtain ⟨u, hu, hu'⟩ := hk (-((-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (k : ℕ)) • h)
  have hy : ∀ i l, K.δ l (if i = k then u else K.δ i z) = K.δ l (K.δ i z) := by
    intro i l
    split_ifs with hi
    · subst hi
      exact hu l
    · rfl
  obtain ⟨w, hw⟩ := exists_filler j (fun i => if i = k then u else K.δ i z) fun a b hab _ _ => by
    rw [hy, hy]
    exact ConcreteCategory.congr_hom (K.δ_comp_δ hab) z
  refine ⟨K.δ j w, fun i => ?_, ?_⟩
  · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne j i).symm
    rw [face_face rfl hl, face_face rfl hl, hw _ (Fin.succAbove_ne j i), hy]
  · have h1 := (sum_simplexClass w).trans (sum_simplexClass z).symm
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Fintype.sum_eq_add j k hjk fun i hi => ?_,
      hw k hjk.symm, if_pos rfl, hu', map_zsmul] at h1
    · generalize simplexClass (K.δ j w) = a at h1 ⊢
      generalize simplexClass (K.δ j z) = b at h1 ⊢
      generalize simplexClass (K.δ k z) = c at h1
      generalize (K.chainComplex (AddCommGrpCat.of ℤ)).homologyι (n + 1) h = d at h1 ⊢
      rw [← sub_eq_zero]
      obtain ha | ha := neg_one_pow_eq_or ℤ (j : ℕ) <;>
        obtain hb | hb := neg_one_pow_eq_or ℤ (k : ℕ) <;> rw [ha, hb] at h1
      · refine Eq.trans ?_ h1
        module
      · refine Eq.trans ?_ h1
        module
      · refine Eq.trans ?_ (neg_eq_zero.2 h1)
        module
      · refine Eq.trans ?_ (neg_eq_zero.2 h1)
        module
    · rw [hw i hi.1, if_neg hi.2, sub_self]

/-- A simplex can be changed if the simplex can be changed that is obtained from it by moving one
of its vertices to the vertex before. -/
theorem CanBeChanged.of_σ_δ [SSet.KanComplex K] (k : Fin (n + 1)) (u : K _⦋n + 1⦌)
    (h : CanBeChanged (K.σ k (K.δ k.succ u))) : CanBeChanged u := by
  have h1 : K.δ k.castSucc.castSucc (K.σ k.castSucc u) = u :=
    ConcreteCategory.congr_hom K.δ_comp_σ_self u
  have h2 : K.δ k.succ.succ (K.σ k.castSucc u) = K.σ k (K.δ k.succ u) :=
    ConcreteCategory.congr_hom (K.δ_comp_σ_of_gt (Fin.castSucc_lt_succ)) u
  rw [← h2] at h
  have h3 := h.face _ (j := k.castSucc.castSucc)
    (k.castSucc.castSucc_lt_succ.trans (Fin.succ_lt_succ_iff.2 k.castSucc_lt_succ)).ne
  rwa [h1] at h3

/-- The map of a simplex to itself that moves its vertices up to a given one to the first. -/
def collapse (n k : ℕ) : ⦋n⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if (i : ℕ) ≤ k then 0 else i, fun i j hij => by
    beta_reduce
    split_ifs with h h' h'
    · rfl
    · exact Fin.zero_le _
    · exact absurd ((Fin.le_def.1 hij).trans h') h
    · exact hij⟩

/-- One more vertex is moved. -/
theorem σ_δ_collapse (k : Fin (n + 1)) :
    SimplexCategory.σ k ≫ SimplexCategory.δ k.succ ≫ collapse (n + 1) k =
      collapse (n + 1) (k + 1) := by
  ext i
  have h1 : (collapse (n + 1) (k + 1)).toOrderHom i = if (i : ℕ) ≤ k + 1 then 0 else i := rfl
  have h2 : (SimplexCategory.σ k ≫ SimplexCategory.δ k.succ ≫ collapse (n + 1) k).toOrderHom i =
      if ((k.succ.succAbove (k.predAbove i) : Fin (n + 2)) : ℕ) ≤ k then 0 else
        k.succ.succAbove (k.predAbove i) := rfl
  rw [h1, h2]
  have h3 : ((k.succ.succAbove (k.predAbove i) : Fin (n + 2)) : ℕ) =
      if (i : ℕ) = k + 1 then (k : ℕ) else i := by
    simp only [Fin.succAbove, Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp_all <;> lia
  rw [h3]
  split_ifs <;> simp_all <;> lia

/-- **The Hurewicz theorem, surjectivity**, relative to a simplex: every class in the homology in
degree `n + 1` is the difference of the class of a given simplex and of the class of a simplex with
the same boundary. -/
theorem exists_simplex_add [SSet.KanComplex K]
    (hK : ∀ m ≤ n + 1, ∀ f : (∂Δ[m] : SSet.{0}) ⟶ K, ∃ g : Δ[m] ⟶ K, ∂Δ[m].ι ≫ g = f)
    (y : K _⦋n + 1⦌) (h : (K.homology (AddCommGrpCat.of ℤ) (n + 1) : AddCommGrpCat.{0})) :
    ∃ y' : K _⦋n + 1⦌, (∀ i, K.δ i y' = K.δ i y) ∧ simplexClass y' = simplexClass y +
      (K.chainComplex (AddCommGrpCat.of ℤ)).homologyι (n + 1) h := by
  have key : ∀ j k, j + k = n + 1 → CanBeChanged (K.map (collapse (n + 1) k).op y) := by
    intro j
    induction j with
    | zero =>
      intro k hk
      let v : K _⦋0⦌ := K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op y
      have hv : K.map (collapse (n + 1) k).op y = constSimplex v (n + 1) := by
        change _ = K.map _ (K.map _ y)
        rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp]
        refine congrArg (fun f : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ => K.map f.op y) ?_
        ext i
        exact congrArg Fin.val (if_pos (by lia : (i : ℕ) ≤ k))
      rw [hv]
      intro h
      obtain ⟨p, hp⟩ := homologyι_mem_sphereClasses hK v h
      exact ⟨p.1, fun i => (p.2 i).trans (δ_constSimplex v i).symm, by rw [hp, add_sub_cancel]⟩
    | succ j ih =>
      intro k hk
      refine CanBeChanged.of_σ_δ (⟨k, by lia⟩ : Fin (n + 1)) _ ?_
      have hσ := ih (k + 1) (by lia)
      rw [← σ_δ_collapse ⟨k, by lia⟩, op_comp, op_comp, Functor.map_comp, Functor.map_comp] at hσ
      exact hσ
  have h0 : collapse (n + 1) 0 = 𝟙 _ := by
    ext i
    change ((if (i : ℕ) ≤ 0 then 0 else i : Fin (n + 2)) : ℕ) = i
    split_ifs with hi
    · exact (Nat.le_zero.1 hi).symm
    · rfl
  have := key (n + 1) 0 rfl
  rw [h0] at this
  simpa using this h

end CoherentPoint
