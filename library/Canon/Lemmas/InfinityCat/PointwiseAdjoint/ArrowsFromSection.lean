import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionArrows
import Canon.Lemmas.InfinityCat.PrismLifting

/-!
# Arrows out of a coCartesian section

For an inner fibration `q : N ⟶ S` and maps `a, b : K ⟶ N` over the same map to `S`, the
vertical arrows from values of `a` to values of `b` form a left fibration over `K` as soon as `a`
sends edges to coCartesian edges; nothing is asked of `b`. So the arrows out of a coCartesian
section vary covariantly in arbitrary targets.

A square of cylinders lifts from its initial end as soon as the sources of the arrows move along
coCartesian edges, because every new simplex of the cylinder starts at a source.

## Main results

* `InfinityCat.exists_lift_square_zero_of_source`: the square.
* `InfinityCat.sectionArrows.leftFibrations_proj_of_source`: the left fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

noncomputable section

namespace InfinityCat

variable {C S N K : SSet.{u}}

/-- A simplex of a cylinder on neither end starts on the end `0`. -/
theorem app_const_zero_eq_of_notMem_endsUnion {B T₀ : SSet.{u}} (i : T₀ ⟶ B) {n : ℕ}
    (x : (Δ[1] ⊗ B : SSet.{u}) _⦋n⦌) (hx : x ∉ (endsUnion i).obj (op ⦋n⦌)) :
    (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x.1 =
      stdSimplex.obj₀Equiv.symm 0 := by
  refine asOrderHom_injective fun j => ?_
  change stdSimplex.asOrderHom x.1 0 = 0
  by_contra h
  have h1 : ∀ l, stdSimplex.asOrderHom x.1 l = 1 := fun l => by
    have h0 : stdSimplex.asOrderHom x.1 0 = 1 := Fin.eq_one_of_ne_zero _ h
    exact le_antisymm (Fin.le_last _) (h0.ge.trans ((stdSimplex.asOrderHom x.1).monotone
      (Fin.zero_le l)))
  refine hx (Or.inl (Or.inr ⟨x.2, ?_⟩))
  refine Prod.ext (asOrderHom_injective fun l => ?_) rfl
  exact (h1 l).symm

/-- From the end `0`: a square lifts when two sides, the square over any subobject and the end
are given, and the side at the sources consists of coCartesian edges. -/
theorem exists_lift_square_zero_of_source {q : C ⟶ S} [InnerFibration q] {B : SSet.{u}}
    (A : B.Subcomplex) (u : Fin 2 → (Δ[1] ⊗ B ⟶ C))
    (c : Δ[1] ⊗ (Δ[1] ⊗ (A : SSet.{u})) ⟶ C) (a : Δ[1] ⊗ B ⟶ C)
    (w : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ S)
    (hc : ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε (A : SSet.{u}) ≫ c =
      (Δ[1] : SSet.{u}) ◁ A.ι ≫ u ε)
    (hua : ∀ ε, endIncl 0 B ≫ u ε = endIncl ε B ≫ a)
    (hca : endIncl 0 _ ≫ c = (Δ[1] : SSet.{u}) ◁ A.ι ≫ a)
    (hu : ∀ ε, u ε ≫ q = (Δ[1] : SSet.{u}) ◁ endIncl ε B ≫ w)
    (hcq : c ≫ q = (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ A.ι) ≫ w)
    (haq : a ≫ q = endIncl 0 _ ≫ w)
    (hedge : ∀ b : B _⦋0⦌, IsCoCartesianEdge q (cylinderEdge (u 0) b)) :
    ∃ H : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ C, H ≫ q = w ∧
      (∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε B ≫ H = u ε) ∧
        (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ A.ι) ≫ H = c ∧ endIncl 0 _ ≫ H = a := by
  obtain ⟨g, hgu, hgc, hgq⟩ := exists_square_desc A.ι u c q w hc hu hcq
  have hvert : ∀ b : (Δ[1] ⊗ B : SSet.{u}) _⦋0⦌, b ∈ (endsUnion A.ι).obj (op ⦋0⦌) := fun b => by
    obtain ⟨ε, k, rfl⟩ := exists_endIncl_app_eq b
    exact ((endsUnion.ofEnd A.ι ε).app _ k).2
  obtain ⟨H, hHA, hHa, hHq⟩ := exists_lift_homotopy_zero (p := q) (endsUnion A.ι) hvert g a w
    (endsUnion.hom_ext _ (fun ε => by
      rw [endIncl_naturality_assoc, hgu, ← Category.assoc _ (endsUnion A.ι).ι, endsUnion.ofEnd_ι,
        hua])
      (by
      rw [endIncl_naturality_assoc, hgc, ← Category.assoc _ (endsUnion A.ι).ι,
        endsUnion.ofCylinder_ι, hca]))
    hgq haq
    (fun k b _ hb => by
      have e : (⟨(Δ[1] ⊗ B : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b,
          hvert _⟩ : (endsUnion A.ι : SSet.{u}) _⦋0⦌) = (endsUnion.ofEnd A.ι 0).app _
            (B.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b.2) :=
        Subtype.ext (Prod.ext (app_const_zero_eq_of_notMem_endsUnion A.ι b hb) rfl)
      refine (congrArg (fun z => IsCoCartesianEdge q (cylinderEdge g z)) e).mpr ?_
      rw [← cylinderEdge_whiskerLeft, hgu]
      exact hedge _)
  refine ⟨H, hHq, fun ε => ?_, ?_, hHa⟩
  · rw [← endsUnion.ofEnd_ι A.ι ε, whiskerLeft_comp_assoc, hHA, hgu]
  · rw [← endsUnion.ofCylinder_ι A.ι, whiskerLeft_comp_assoc, hHA, hgc]

namespace sectionArrows

variable {q : N ⟶ S} {a b : K ⟶ N}

/-- **Arrows out of a coCartesian section form a left fibration.** -/
theorem leftFibrations_proj_of_source [InnerFibration q] (hab : a ≫ q = b ≫ q)
    (ha : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (a.app _ e)) :
    SSet.leftFibrations (proj q a b) := by
  refine SSet.leftFibrations_of_homotopy_lift _ fun n A g w v hg hw hgw => ?_
  obtain ⟨H, hHq, hHu, hHc, hHa⟩ := exists_lift_square_zero_of_source A ![v ≫ a, v ≫ b]
    (squareSwap _ ≫ arrow g) (arrow w) ((Δ[1] : SSet.{u}) ◁ snd _ _ ≫ v ≫ a ≫ q)
    (fun ε => by
      rw [← Category.assoc, whiskerLeft_endIncl_squareSwap]
      match ε with
      | 0 =>
        change _ = _ ≫ v ≫ a
        rw [endIncl_zero_arrow, reassoc_of% hg]
      | 1 =>
        change _ = _ ≫ v ≫ b
        rw [endIncl_one_arrow, reassoc_of% hg])
    (fun ε => by
      match ε with
      | 0 =>
        change _ ≫ v ≫ a = _
        rw [endIncl_zero_arrow, reassoc_of% hw]
      | 1 =>
        change _ ≫ v ≫ b = _
        rw [endIncl_one_arrow, reassoc_of% hw])
    (by
      rw [← Category.assoc, endIncl_squareSwap, ← arrow_comp, ← arrow_comp]
      exact congrArg arrow hgw)
    (fun ε => by
      rw [← whiskerLeft_comp_assoc, lift_snd, whiskerLeft_id, Category.id_comp]
      match ε with
      | 0 =>
        change (v ≫ a) ≫ q = _
        rw [Category.assoc]
      | 1 =>
        change (v ≫ b) ≫ q = _
        rw [Category.assoc, hab])
    (by
      rw [Category.assoc, arrow_comp_proj, reassoc_of% hg, ← whiskerLeft_comp_assoc,
        whiskerLeft_snd, whiskerLeft_comp_assoc, ← Category.assoc, ← Category.assoc,
        ← Category.assoc]
      simp only [← Category.assoc]
      refine congrArg (· ≫ a ≫ q) ?_
      refine congrArg (· ≫ v) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)
    (by rw [arrow_comp_proj, reassoc_of% hw, endIncl_naturality_assoc])
    (fun k => by
      change IsCoCartesianEdge q (cylinderEdge (v ≫ a) k)
      rw [cylinderEdge_comp]
      exact ha _)
  obtain ⟨m, hm, hmH⟩ := exists_lift (q := q) (a := a) (b := b) v (squareSwap _ ≫ H)
    (by rw [← Category.assoc, endIncl_squareSwap, hHu 0]; rfl)
    (by rw [← Category.assoc, endIncl_squareSwap, hHu 1]; rfl)
    (by
      rw [Category.assoc, hHq]
      simp only [← Category.assoc]
      refine congrArg (· ≫ a ≫ q) ?_
      refine congrArg (· ≫ v) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)
  refine ⟨m, hom_ext ?_ ?_, hom_ext ?_ ?_, hm⟩
  · rw [Category.assoc, hm, hg]
  · rw [arrow_comp, hmH, ← Category.assoc, squareSwap_naturality, Category.assoc, hHc,
      ← Category.assoc, squareSwap_squareSwap, Category.id_comp]
  · rw [Category.assoc, hm]
    exact hw.symm
  · rw [arrow_comp, hmH, ← Category.assoc, whiskerLeft_endIncl_squareSwap, hHa]

end sectionArrows

end InfinityCat
