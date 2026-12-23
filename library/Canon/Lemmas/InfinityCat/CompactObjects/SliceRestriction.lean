import Canon.InfinityFoundations.LocalObject
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Restriction of slices along monomorphisms

For a quasicategory `C`, a diagram `p : K ⟶ C` and a monomorphism `i : L ⟶ K`, the restriction
`C^{p/} ⟶ C^{(i ≫ p)/}` is a left fibration (Lurie, *Higher topos theory*, Proposition 2.1.2.1
and Proposition 4.2.1.5).  A homotopy with given lift of its initial end and of its part over a
simplicial subset gives cones on a union of cylinders, and the remaining new edges at first
vertices are degenerate, as they sit at the diagram.

## Main results

* `InfinityCat.altSlice.lift_restrict`: restriction of a map to the slice.
* `InfinityCat.altSlice.leftFibrations_restrict`: restriction is a left fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.altSlice

variable {K L C Z : SSet.{u}}

/-- The restriction of a map to the slice is given by the restriction of its cylinder. -/
theorem lift_restrict (i : L ⟶ K) {p : K ⟶ C} (G : (K ⊗ Z) ⊗ Δ[1] ⟶ C) (v : Z ⟶ C)
    (h₀ : ι₀ ≫ G = fst K Z ≫ p) (h₁ : ι₁ ≫ G = snd K Z ≫ v) :
    lift G v h₀ h₁ ≫ restrict i p = lift ((i ▷ Z) ▷ Δ[1] ≫ G) v
      (by rw [ι₀_comp_assoc, h₀, whiskerRight_fst_assoc])
      (by rw [ι₁_comp_assoc, h₁, whiskerRight_snd_assoc]) := by
  ext m z
  refine altSlice.obj_ext ?_ rfl
  change (i ▷ _) ▷ Δ[1] ≫ (K ◁ (yonedaEquiv (n := m.unop)).symm z) ▷ Δ[1] ≫ G =
    (L ◁ (yonedaEquiv (n := m.unop)).symm z) ▷ Δ[1] ≫ (i ▷ Z) ▷ Δ[1] ≫ G
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whisker_exchange]

/-- Restriction of slices along a monomorphism is a left fibration. -/
theorem leftFibrations_restrict [Quasicategory C] (i : L ⟶ K) [Mono i] (p : K ⟶ C) :
    leftFibrations (restrict i p) := by
  refine leftFibrations_of_homotopy_lift _ fun n A g w v hg hw hgw => ?_
  obtain ⟨G, vA, hG₀, hG₁, rfl⟩ := exists_lift_eq g
  obtain ⟨W, vW, hW₀, hW₁, rfl⟩ := exists_lift_eq w
  obtain ⟨V, vV, hV₀, hV₁, rfl⟩ := exists_lift_eq v
  rw [lift_restrict, comp_lift] at hg hw
  obtain ⟨hGV, rfl⟩ := eq_of_lift_eq hg
  obtain ⟨hWV, rfl⟩ := eq_of_lift_eq hw
  rw [comp_lift, comp_lift] at hgw
  obtain ⟨hGW, -⟩ := eq_of_lift_eq hgw
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let R : K.Subcomplex := Subcomplex.range i
  let eR : L ≅ (R : SSet.{u}) := asIso (Subcomplex.toRange i)
  have heR : eR.inv ≫ i = R.ι := (Iso.inv_comp_eq _).2 (Subcomplex.toRange_ι _).symm
  let A₂ : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).Subcomplex := A.preimage (snd _ _)
  let eA : (A₂ : SSet.{u}) ⟶ Δ[1] ⊗ (A : SSet.{u}) :=
    CartesianMonoidalCategory.lift (A₂.ι ≫ fst _ _) (Subcomplex.lift (A₂.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  have heA : eA ≫ Δ[1] ◁ A.ι = A₂.ι := rfl
  let S : (K ⊗ (Δ[1] ⊗ Δ[n + 1])).Subcomplex := R.unionProd A₂
  have sqS := (Subcomplex.unionProd.isPushout R A₂).map (tensorRight (Δ[1] : SSet.{u}))
  let Gs : (S : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    sqS.desc ((K ◁ eA) ▷ Δ[1] ≫ G) ((eR.inv ▷ _) ▷ Δ[1] ≫ V) (by
      ext d ⟨⟨k, a⟩, t⟩
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hGV d)
        (((eR.inv.app d k, eA.app d a), t) : ((L ⊗ (Δ[1] ⊗ (A : SSet.{u}))) ⊗ Δ[1]).obj d)
      have hk : i.app d (eR.inv.app d k) = k.1 :=
        ConcreteCategory.congr_hom (NatTrans.congr_app heR d) k
      exact (congrArg (fun x => G.app d ((x, eA.app d a), t)) hk).symm.trans h)
  have hGs₁ : (Subcomplex.unionProd.ι₁ R A₂) ▷ Δ[1] ≫ Gs = (K ◁ eA) ▷ Δ[1] ≫ G :=
    sqS.inl_desc _ _ _
  have hGs₂ : (Subcomplex.unionProd.ι₂ R A₂) ▷ Δ[1] ≫ Gs = (eR.inv ▷ _) ▷ Δ[1] ≫ V :=
    sqS.inr_desc _ _ _
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S Gs (fst _ _ ≫ p) (snd _ _ ≫ vV)
    (by
      apply (Subcomplex.unionProd.isPushout R A₂).hom_ext
      · rw [← ι₀_comp_assoc, hGs₁, ι₀_comp_assoc, hG₀]
        rfl
      · rw [← ι₀_comp_assoc, hGs₂, ι₀_comp_assoc, hV₀, Subcomplex.unionProd.ι₂_ι_assoc,
          whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← heR, Category.assoc])
    (by
      apply (Subcomplex.unionProd.isPushout R A₂).hom_ext
      · rw [← ι₁_comp_assoc, hGs₁, ι₁_comp_assoc, hG₁]
        rfl
      · rw [← ι₁_comp_assoc, hGs₂, ι₁_comp_assoc, hV₁]
        rfl)
  let B : SSet.{u} := (K ⊗ Δ[n + 1]) ⊗ Δ[1]
  let A' : B.Subcomplex := (R.unionProd A).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let r : Δ[1] ⊗ B ⟶ (K ⊗ (Δ[1] ⊗ Δ[n + 1])) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)))
      (snd _ _ ≫ snd _ _)
  have hmem : ∀ {d : SimplexCategoryᵒᵖ} (k : K.obj d) (s : (Δ[1] : SSet.{u}).obj d)
      (y : (Δ[n + 1] : SSet.{u}).obj d), (k, y) ∈ (R.unionProd A).obj d →
        (k, (s, y)) ∈ S.obj d := fun k s y h =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff R A (k, y)).1 h)
  have hr : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ A'.ι ≫ r) ≤
      S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) := by
    rintro d _ ⟨⟨s, ⟨⟨k, y⟩, t⟩, hy⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hy).imp id (hmem k s y))
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (j : Fin 2),
      endSimplex d j ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d := fun d j =>
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
  have hA' : ∀ b : B _⦋0⦌, b ∈ A'.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨l, hl, hl₀⟩ := HomInitial.exists_extension_zero A' hA' (Subcomplex.lift _ hr ≫ f) W
    (by
      ext d ⟨⟨⟨k, y⟩, t⟩, hy⟩
      change f.app d ⟨((k, ((SSet.const z : (A' : SSet.{u}) ⟶ Δ[1]).app d ⟨((k, y), t), hy⟩, y)),
        t), _⟩ = W.app d ((k, y), t)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with h | h
      · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        fin_cases j
        · exact (hf₀ d _ rfl).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hW₀ d)
            ((k, y) : (K ⊗ Δ[n + 1]).obj d)).symm
        · exact (hf₁ d _ rfl).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hW₁ d)
            ((k, y) : (K ⊗ Δ[n + 1]).obj d)).symm
      · refine (hfG d _ (hmem k _ y h)).trans ?_
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with hy' | hk
        · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hGs₁ d)
            ((((k, ⟨((SSet.const z : (A' : SSet.{u}) ⟶ Δ[1]).app d ⟨((k, y), t), hy⟩, y), hy'⟩),
              t)) : ((K ⊗ (A₂ : SSet.{u})) ⊗ Δ[1]).obj d)).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app hGW d)
              (((k, ⟨y, hy'⟩), t) : ((K ⊗ (A : SSet.{u})) ⊗ Δ[1]).obj d))
        · obtain ⟨l, rfl⟩ := hk
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app hGs₂ d)
            ((((⟨i.app d l, l, rfl⟩, ((SSet.const z : (A' : SSet.{u}) ⟶ Δ[1]).app d
              ⟨((i.app d l, y), t), hy⟩, y)), t)) :
              (((R : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[n + 1])) ⊗ Δ[1]).obj d)).trans ?_
          have hel : eR.inv.app d ⟨i.app d l, l, rfl⟩ = l :=
            ConcreteCategory.congr_hom (NatTrans.congr_app eR.hom_inv_id d) l
          exact (congrArg (fun a => V.app d ((a, ((SSet.const z : (A' : SSet.{u}) ⟶ Δ[1]).app d
              ⟨((i.app d l, y), t), hy⟩, y)), t)) hel).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app hWV d)
              (((l, y), t) : ((L ⊗ Δ[n + 1]) ⊗ Δ[1]).obj d)).symm)
    fun m b _ hb => by
      have ht : b.2 0 = 0 := by
        by_contra h
        refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_))
        rw [show b.2 = endSimplex _ 1 from SSet.stdSimplex.ext _ _ fun i => ?_]
        · exact hends _ 1
        · have hle : (b.2 0).val ≤ (b.2 i).val :=
            Fin.le_def.1 ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i))
          have h' : (b.2 0).val = 1 := by
            have := (b.2 0).isLt
            rw [Fin.ext_iff] at h
            simp at h
            omega
          change b.2 i = 1
          exact Fin.ext (by have := (b.2 i).isLt; simp; omega)
      refine ⟨p.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1.1), ?_⟩
      refine (hf₀ _ _ (SSet.stdSimplex.ext _ _ fun _ => ?_)).trans ?_
      · exact ht
      · change p.app _ _ = C.σ 0 _
        rw [← SSet.σ_naturality_apply]
        exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => p.app _
          (K.map r.op (K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1.1)))
          (Subsingleton.elim _ _)
  let T : (K ⊗ (Δ[1] ⊗ Δ[n + 1])) ⊗ Δ[1] ⟶ Δ[1] ⊗ B :=
    CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _)
        (fst _ _ ≫ snd _ _ ≫ snd _ _)) (snd _ _))
  have hlf : ∀ d (k : K.obj d) (s : (Δ[1] : SSet.{u}).obj d) (y : (Δ[n + 1] : SSet.{u}).obj d)
      (t : (Δ[1] : SSet.{u}).obj d) (hy : ((k, y), t) ∈ A'.obj d),
      (T ≫ l).app d (((k, (s, y)), t)) = f.app d ⟨((k, (s, y)), t),
        (Subcomplex.mem_unionProd_iff _ _ _).2
          (((Subcomplex.mem_unionProd_iff _ _ _).1 hy).imp id (hmem k s y))⟩ :=
    fun d k s y t hy =>
      congrArg (fun ψ => ψ.app d ((s, ⟨((k, y), t), hy⟩) : (Δ[1] ⊗ (A' : SSet.{u})).obj d)) hl
  have hside : ∀ d (k : K.obj d) (s : (Δ[1] : SSet.{u}).obj d)
      (y : (Δ[n + 1] : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d)
      (h : (k, y) ∈ (R.unionProd A).obj d),
      (T ≫ l).app d (((k, (s, y)), t)) = Gs.app d (⟨(k, (s, y)), hmem k s y h⟩, t) :=
    fun d k s y t h => (hlf d k s y t ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))).trans
      (hfG d _ (hmem k s y h))
  have hend : ∀ d (k : K.obj d) (y : (Δ[n + 1] : SSet.{u}).obj d) (j : Fin 2),
      ((k, y), endSimplex d j) ∈ A'.obj d := fun d k y j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d j))
  refine ⟨lift (T ≫ l) vV ?_ ?_, ?_, ?_, ?_⟩
  · ext d ⟨k, s, y⟩
    exact (hlf d k s y _ (hend d k y 0)).trans (hf₀ d _ rfl)
  · ext d ⟨k, s, y⟩
    exact (hlf d k s y _ (hend d k y 1)).trans (hf₁ d _ rfl)
  · rw [comp_lift]
    congr 1
    ext d ⟨⟨k, s, y⟩, t⟩
    exact (hside d k s y.1 t ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl y.2))).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hGs₁ d)
        ((((k, ⟨(s, y.1), y.2⟩), t)) : ((K ⊗ (A₂ : SSet.{u})) ⊗ Δ[1]).obj d))
  · rw [comp_lift]
    congr 1
  · rw [lift_restrict]
    congr 1
    ext d ⟨⟨l', s, y⟩, t⟩
    refine (hside d (i.app d l') s y t
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨l', rfl⟩))).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hGs₂ d)
        ((((⟨i.app d l', l', rfl⟩, (s, y)), t)) :
          (((R : SSet.{u}) ⊗ (Δ[1] ⊗ Δ[n + 1])) ⊗ Δ[1]).obj d)).trans ?_)
    exact congrArg (fun a => V.app d ((a, (s, y)), t))
      (ConcreteCategory.congr_hom (NatTrans.congr_app eR.hom_inv_id d) l')

end InfinityCat.altSlice
