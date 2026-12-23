/-
Deforming a highly connected Kan complex.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Deforming a highly connected Kan complex

Let `K` be a Kan complex in which the boundaries of simplices below dimension `d + 1` can be filled.
Then maps to `K` extend along inclusions of simplicial sets below dimension `d + 1`, and `K` is
deformed to a map that is constant on all simplices below dimension `d`.
-/

open CategoryTheory Limits Simplicial SSet MonoidalCategory

namespace Hurewicz

universe u

variable {A B K : SSet.{u}}

open relativeCellComplexOfMono in
/-- If the boundaries of simplices below dimension `d` can be filled in `K`, maps to `K` extend
along inclusions into simplicial sets below dimension `d`. -/
theorem exists_extension (i : A ⟶ B) [Mono i] {d : ℕ} [B.HasDimensionLT d]
    (hK : ∀ n, n < d → ∀ f : (∂Δ[n] : SSet.{u}) ⟶ K, ∃ g : Δ[n] ⟶ K, ∂Δ[n].ι ≫ g = f)
    (f : A ⟶ K) : ∃ g : B ⟶ K, i ≫ g = f := by
  have hi : ∀ e, Subcomplex.range i ≤ skeletonOfMono i e := fun e => le_sup_left
  have key : ∀ e, e ≤ d → ∃ g : (skeletonOfMono i e : SSet.{u}) ⟶ K,
      Subcomplex.lift i (hi e) ≫ g = f := by
    intro e
    induction e with
    | zero =>
      intro _
      have h0 : (skeletonOfMono i 0 : B.Subcomplex) ≤ Subcomplex.range i :=
        (skeletonOfMono_zero i).le
      refine ⟨Subcomplex.homOfLE h0 ≫ inv (Subcomplex.toRange i) ≫ f, ?_⟩
      have e1 : Subcomplex.lift i (hi 0) ≫ Subcomplex.homOfLE h0 = Subcomplex.toRange i := rfl
      rw [reassoc_of% e1, IsIso.hom_inv_id_assoc]
    | succ e ih =>
      intro he
      obtain ⟨g, hg⟩ := ih (by lia)
      choose u hu using fun c : Cell i e => hK e (by lia) (c.ιSigmaBoundary ≫ t i e ≫ g)
      have h : t i e ≫ g = l i e ≫ Sigma.desc u := by
        refine Sigma.hom_ext _ _ fun c => ?_
        rw [Cell.ι_l_assoc, Sigma.ι_desc, hu]
      refine ⟨(isPushout i e).desc g (Sigma.desc u) h, ?_⟩
      have e1 : Subcomplex.lift i (hi (e + 1)) = Subcomplex.lift i (hi e) ≫ r i e := rfl
      rw [e1, Category.assoc, IsPushout.inl_desc, hg]
  obtain ⟨g, hg⟩ := key d le_rfl
  have htop : (skeletonOfMono i d : B.Subcomplex) = ⊤ := by
    rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ d]
    intro n hn x _
    rw [skeletonOfMono_obj_eq_top i hn]
    trivial
  refine ⟨Subcomplex.lift (𝟙 B) (by rw [htop]; exact le_top) ≫ g, ?_⟩
  rw [← hg]
  rfl

/-- A simplex in the boundary of the interval is constant. -/
theorem asOrderHom_eq_of_mem_boundary {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj n)
    (hs : s ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n) (i j : Fin (n.unop.len + 1)) :
    stdSimplex.asOrderHom s i = stdSimplex.asOrderHom s j := by
  by_contra hij
  refine hs fun k => ?_
  generalize stdSimplex.asOrderHom s = f at hij
  have h : f i = k ∨ f j = k := by lia
  exact h.elim (fun h => ⟨i, h⟩) fun h => ⟨j, h⟩

open Classical in
/-- Two maps, glued to a map from the two ends of a cylinder. -/
noncomputable def glueEnds (f g : A ⟶ K) : A ⊗ (∂Δ[1] : SSet.{u}) ⟶ K where
  app n := ↾fun x => if stdSimplex.asOrderHom x.2.1 0 = 0 then f.app n x.1 else g.app n x.1
  naturality m n θ := by
    ext x
    have h : stdSimplex.asOrderHom (((A ⊗ (∂Δ[1] : SSet.{u})).map θ x).2.1) 0 =
        stdSimplex.asOrderHom x.2.1 0 :=
      asOrderHom_eq_of_mem_boundary x.2.1 x.2.2 _ _
    change (if stdSimplex.asOrderHom (((A ⊗ (∂Δ[1] : SSet.{u})).map θ x).2.1) 0 = 0 then
      f.app n (A.map θ x.1) else g.app n (A.map θ x.1)) = K.map θ
        (if stdSimplex.asOrderHom x.2.1 0 = 0 then f.app m x.1 else g.app m x.1)
    rw [h]
    split_ifs
    · exact ConcreteCategory.congr_hom (f.naturality θ) x.1
    · exact ConcreteCategory.congr_hom (g.naturality θ) x.1

/-- The values of the glued map at the first end. -/
theorem glueEnds_of_eq_zero (f g : A ⟶ K) {n : SimplexCategoryᵒᵖ}
    (x : (A ⊗ (∂Δ[1] : SSet.{u})).obj n) (hx : stdSimplex.asOrderHom x.2.1 0 = 0) :
    (glueEnds f g).app n x = f.app n x.1 :=
  if_pos hx

/-- The values of the glued map at the second end. -/
theorem glueEnds_of_ne_zero (f g : A ⟶ K) {n : SimplexCategoryᵒᵖ}
    (x : (A ⊗ (∂Δ[1] : SSet.{u})).obj n) (hx : stdSimplex.asOrderHom x.2.1 0 ≠ 0) :
    (glueEnds f g).app n x = g.app n x.1 :=
  if_neg hx

/-- If the boundaries of simplices up to dimension `d` can be filled in `K`, two maps from a
simplicial set below dimension `d` to `K` are homotopic. -/
theorem exists_homotopy {d : ℕ} [A.HasDimensionLT d]
    (hK : ∀ n, n < d + 1 → ∀ f : (∂Δ[n] : SSet.{u}) ⟶ K, ∃ g : Δ[n] ⟶ K, ∂Δ[n].ι ≫ g = f)
    (f g : A ⟶ K) : ∃ h : A ⊗ Δ[1] ⟶ K, ι₀ ≫ h = f ∧ ι₁ ≫ h = g := by
  have : (A ⊗ (Δ[1] : SSet.{u})).HasDimensionLT (d + 1) := hasDimensionLT_prod _ _ d 2 _
  have : Mono (A ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) :=
    ⟨fun u v h => CartesianMonoidalCategory.hom_ext _ _
      (by simpa using h =≫ CartesianMonoidalCategory.fst _ _)
      ((cancel_mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).1
        (by simpa using h =≫ CartesianMonoidalCategory.snd _ _))⟩
  obtain ⟨h, hh⟩ := exists_extension (A ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) hK
    (glueEnds f g)
  have hb : ∀ (k : Fin 2) (n : SimplexCategoryᵒᵖ),
      stdSimplex.const.{u} 1 k n ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
    intro k n hs
    obtain ⟨i, hi⟩ := hs (1 - k)
    have hi' : k = 1 - k := hi
    omega
  refine ⟨h, ?_, ?_⟩
  · ext n x
    let y : (A ⊗ (∂Δ[1] : SSet.{u})).obj n := (x, ⟨stdSimplex.const 1 0 n, hb 0 n⟩)
    exact (ConcreteCategory.congr_hom (congr_app hh n) y).trans
      (glueEnds_of_eq_zero f g y rfl)
  · ext n x
    let y : (A ⊗ (∂Δ[1] : SSet.{u})).obj n := (x, ⟨stdSimplex.const 1 1 n, hb 1 n⟩)
    exact (ConcreteCategory.congr_hom (congr_app hh n) y).trans
      (glueEnds_of_ne_zero f g y one_ne_zero)

/-- A simplex in the horn of the interval at a vertex is constant. -/
theorem eq_const_of_mem_horn (k : Fin 2) {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj n)
    (hs : s ∈ (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).obj n) : s = stdSimplex.const 1 k n := by
  refine stdSimplex.objEquiv.injective ?_
  ext i : 3
  by_contra hi
  refine hs (Set.eq_univ_of_forall fun j => ?_)
  by_cases hj : j = k
  · exact Or.inr hj
  · refine Or.inl ⟨i, ?_⟩
    have hi' : stdSimplex.asOrderHom s i ≠ k := hi
    lia

open modelCategoryQuillen in
/-- **Homotopy extension** in a Kan complex: a map and a homotopy on a subcomplex that starts, or
ends, with the map come from a homotopy. -/
theorem exists_homotopy_extension [KanComplex K] (k : Fin 2) (S : B.Subcomplex) (f : B ⟶ K)
    (h : (S : SSet.{u}) ⊗ Δ[1] ⟶ K)
    (hf : ∀ (n : SimplexCategoryᵒᵖ) (a : (S : SSet.{u}).obj n),
      h.app n ((a, stdSimplex.const 1 k n) : ((S : SSet.{u}) ⊗ Δ[1]).obj n) = f.app n a.1) :
    ∃ H : B ⊗ Δ[1] ⟶ K, (∀ (n : SimplexCategoryᵒᵖ) (b : B.obj n),
      H.app n ((b, stdSimplex.const 1 k n) : (B ⊗ Δ[1]).obj n) = f.app n b) ∧
        S.ι ▷ Δ[1] ≫ H = h := by
  have hw : S.ι ▷ ((Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ≫
      CartesianMonoidalCategory.fst _ _ ≫ f =
        (S : SSet.{u}) ◁ (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ h := by
    ext n x
    have hx := eq_const_of_mem_horn k x.2.1 x.2.2
    have h1 := hf n x.1
    rw [← hx] at h1
    exact h1.symm
  obtain ⟨g, hg₁, hg₂⟩ : ∃ g : (S.unionProd Λ[1, k] : SSet.{u}) ⟶ K,
      Subcomplex.unionProd.ι₁ S Λ[1, k] ≫ g = CartesianMonoidalCategory.fst _ _ ≫ f ∧
        Subcomplex.unionProd.ι₂ S Λ[1, k] ≫ g = h :=
    ⟨(Subcomplex.unionProd.isPushout S Λ[1, k]).desc _ h hw, IsPushout.inl_desc _ _ _ _,
      IsPushout.inr_desc _ _ _ _⟩
  have hA : HasLiftingProperty (S.unionProd Λ[1, k]).ι (terminal.from K) :=
    anodyneExtensions_unionProd_ι S _ (.horn_ι k) _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  obtain ⟨H, hH⟩ : ∃ H : B ⊗ Δ[1] ⟶ K, (S.unionProd Λ[1, k]).ι ≫ H = g := by
    have sq : CommSq g (S.unionProd Λ[1, k]).ι (terminal.from K) (terminal.from _) := ⟨by simp⟩
    exact ⟨sq.lift, sq.fac_left⟩
  subst hH
  refine ⟨H, fun n b => ?_, hg₂⟩
  have hb : stdSimplex.const.{u} 1 k n ∈ (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
    intro hs
    obtain ⟨i, hi⟩ | hi := Set.eq_univ_iff_forall.1 hs (1 - k)
    · have hi' : k = 1 - k := hi
      omega
    · have hi' : 1 - k = k := hi
      omega
  exact ConcreteCategory.congr_hom (congr_app hg₁ n)
    ((b, ⟨stdSimplex.const 1 k n, hb⟩) : (B ⊗ (Λ[1, k] : SSet.{u})).obj n)

/-- The simplices below dimension `d` generate a simplicial set below dimension `d`. -/
theorem hasDimensionLT_skeleton (d : ℕ) : HasDimensionLT (K.skeleton d : SSet.{u}) d := by
  change HasDimensionLT ((⨆ (i : Fin d) (x : K.nonDegenerate i), Subcomplex.ofSimplex x.1 :
    K.Subcomplex) : SSet.{u}) d
  simp only [hasDimensionLT_iSup_iff]
  intro i x
  have : HasDimensionLT (Δ[i] : SSet.{u}) d := Δ[i].hasDimensionLT_of_le (i + 1) d
  rw [← yonedaEquiv.apply_symm_apply x.1, ← Subcomplex.range_eq_ofSimplex]
  infer_instance

/-- **Deformation**: if the boundaries of simplices up to dimension `d` can be filled in a Kan
complex, its identity is homotopic to a map that is constant below dimension `d`. -/
theorem exists_deformation [KanComplex K] {d : ℕ}
    (hK : ∀ n, n < d + 1 → ∀ f : (∂Δ[n] : SSet.{u}) ⟶ K, ∃ g : Δ[n] ⟶ K, ∂Δ[n].ι ≫ g = f)
    (v : K _⦋0⦌) : ∃ r : K ⟶ K, Nonempty (SSet.Homotopy (𝟙 K) r) ∧
      ∀ n, n < d → ∀ x : K _⦋n⦌, r.app _ x = (SSet.const v : K ⟶ K).app _ x := by
  have := hasDimensionLT_skeleton (K := K) d
  obtain ⟨h, h₀, h₁⟩ := exists_homotopy hK (K.skeleton d).ι (SSet.const v)
  obtain ⟨H, hH, hHS⟩ := exists_homotopy_extension 0 (K.skeleton d) (𝟙 K) h fun n a =>
    ConcreteCategory.congr_hom (congr_app h₀ n) a
  refine ⟨ι₁ ≫ H, ⟨⟨H, ?_, rfl, ?_⟩⟩, fun n hn x => ?_⟩
  · ext n x
    exact hH n x
  · ext n x
    exact x.1.2.elim
  · let a : (K.skeleton d : SSet.{u}).obj (.op ⦋n⦌) := ⟨x, K.mem_skeleton x hn⟩
    exact (ConcreteCategory.congr_hom (congr_app hHS (.op ⦋n⦌)) (ι₁.app _ a)).trans
      (ConcreteCategory.congr_hom (congr_app h₁ (.op ⦋n⦌)) a)

end Hurewicz
