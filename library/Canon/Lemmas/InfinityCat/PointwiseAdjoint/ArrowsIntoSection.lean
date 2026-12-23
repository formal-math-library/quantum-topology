import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsFromSection

/-!
# Arrows into a section of Cartesian edges

For an inner fibration `q : N ⟶ S`, a homotopy extends from its end when the edges over the last
vertices of the new simplices are Cartesian.  So a square of cylinders lifts from its final end
as soon as the targets of the arrows move along Cartesian edges, and families of arrows from
values of `a` to values of `b` lift from their ends as soon as `b` sends the edges they move
along to Cartesian edges.  Nothing is asked of `a`.

## Main results

* `InfinityCat.exists_lift_homotopy_one_of_isCartesianEdge`: the homotopy.
* `InfinityCat.sectionArrows.exists_lift_of_target`: the families of arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {E C S N K : SSet.{u}}

/-- From the end `1`: a homotopy given on a simplicial subset with all the vertices extends over
a homotopy in the base when the edges over the last vertices of the new simplices are
Cartesian. -/
theorem exists_lift_homotopy_one_of_isCartesianEdge {p : E ⟶ S} [InnerFibration p] {B : SSet.{u}}
    (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ E)
    (w : B ⟶ E) (v : Δ[1] ⊗ B ⟶ S)
    (hgw : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A : SSet.{u})) ≫ g = A.ι ≫ w)
    (hgv : g ≫ p = Δ[1] ◁ A.ι ≫ v)
    (hwv : w ≫ p = lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ v)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → SSet.IsCartesianEdge p (SSet.yonedaEquiv
        (lift (𝟙 Δ[1]) (const (Y := (A : SSet.{u}))
          ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b, hA _⟩) ≫ g))) :
    ∃ l : Δ[1] ⊗ B ⟶ E, Δ[1] ◁ A.ι ≫ l = g ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ l = w ∧ l ≫ p = v := by
  refine exists_lift_homotopy_of_cells 1 A hA g w v hgw hgv fun n b hb hbA a ha₁ hav hvert => ?_
  obtain ⟨u, hu₁, hu₂, huv⟩ := exists_desc_unionProd ∂Δ[n + 1] 1 horn_one_one_ι a
    (SSet.yonedaEquiv.symm b ≫ w) (Δ[1] ◁ SSet.yonedaEquiv.symm b ≫ v) ha₁
    (by rw [hav, MonoidalCategory.whiskerLeft_comp, Category.assoc])
    (by rw [Category.assoc, hwv, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc,
      comp_lift, comp_const, Category.comp_id])
  obtain ⟨l, hlu, hlv⟩ := SSet.EdgeExtension.exists_lift_prism_of_fills u _ huv
    fun x hx₀ hx₁ hx₂ k c hc σ τ hσ e e₀ e₁ he => by
      subst hc
      have hx : x = (lift (𝟙 Δ[1]) (const (boundaryVertex n (Fin.last (n + 1)))) ≫
          Subcomplex.unionProd.ι₁ Λ[1, 1] ∂Δ[n + 1]).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) := by
        refine Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_)
          (SSet.stdSimplex.ext _ _ fun i => hx₂ i))
        fin_cases i
        exacts [hx₀, hx₁]
      have h := hedge n b hb hbA
      rw [← hvert, ← hu₁] at h
      have he' : e = horn.edge (k + 2) (Fin.last (k + 2)) (Fin.last (k + 1)).castSucc
          (Fin.last (k + 2)) (Fin.le_last _) (by
            rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
            exact Finset.card_le_two.trans (by omega)) := by
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun l => Fin.ext ?_)
        fin_cases l
        · exact e₀
        · exact e₁
      obtain ⟨⟨l⟩⟩ := h k σ τ ((congrArg (σ.app _) he'.symm).trans (he.trans (by rw [hx]; rfl)))
        ⟨hσ⟩
      exact ⟨l.l, l.fac_left, l.fac_right⟩
  refine ⟨l, ?_, ?_, hlv⟩
  · rw [← Subcomplex.unionProd.ι₁_ι_assoc]
    exact (congrArg (_ ≫ ·) hlu).trans hu₁
  · have h := lift (const hornOneVertex) (𝟙 (Δ[n + 1] : SSet.{u})) ≫= hu₂
    rw [lift_snd_assoc, Category.id_comp, ← hlu] at h
    refine Eq.trans ?_ h
    ext m z
    rfl

/-- A simplex of a cylinder on neither end ends on the end `1`. -/
theorem app_const_last_eq_of_notMem_endsUnion {B T₀ : SSet.{u}} (i : T₀ ⟶ B) {n : ℕ}
    (x : (Δ[1] ⊗ B : SSet.{u}) _⦋n⦌) (hx : x ∉ (endsUnion i).obj (op ⦋n⦌)) :
    (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op x.1 =
      stdSimplex.obj₀Equiv.symm 1 := by
  refine asOrderHom_injective fun j => ?_
  change stdSimplex.asOrderHom x.1 (Fin.last n) = 1
  by_contra h
  have h₁ : ∀ l, stdSimplex.asOrderHom x.1 l = 0 := fun l =>
    le_antisymm (((stdSimplex.asOrderHom x.1).monotone (Fin.le_last l)).trans
      (by revert h; generalize stdSimplex.asOrderHom x.1 (Fin.last n) = r; revert r; decide))
      (Fin.zero_le _)
  refine hx (Or.inl (Or.inl ⟨x.2, ?_⟩))
  refine Prod.ext (asOrderHom_injective fun l => ?_) rfl
  exact (h₁ l).symm

/-- From the end `1`: a square lifts when two sides, the square over any subobject and the end
are given, and the side at the targets consists of Cartesian edges. -/
theorem exists_lift_square_one_of_target {q : C ⟶ S} [InnerFibration q] {B : SSet.{u}}
    (A : B.Subcomplex) (u : Fin 2 → (Δ[1] ⊗ B ⟶ C))
    (c : Δ[1] ⊗ (Δ[1] ⊗ (A : SSet.{u})) ⟶ C) (a : Δ[1] ⊗ B ⟶ C)
    (w : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ S)
    (hc : ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε (A : SSet.{u}) ≫ c =
      (Δ[1] : SSet.{u}) ◁ A.ι ≫ u ε)
    (hua : ∀ ε, endIncl 1 B ≫ u ε = endIncl ε B ≫ a)
    (hca : endIncl 1 _ ≫ c = (Δ[1] : SSet.{u}) ◁ A.ι ≫ a)
    (hu : ∀ ε, u ε ≫ q = (Δ[1] : SSet.{u}) ◁ endIncl ε B ≫ w)
    (hcq : c ≫ q = (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ A.ι) ≫ w)
    (haq : a ≫ q = endIncl 1 _ ≫ w)
    (hedge : ∀ b : B _⦋0⦌, SSet.IsCartesianEdge q (cylinderEdge (u 1) b)) :
    ∃ H : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ C, H ≫ q = w ∧
      (∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε B ≫ H = u ε) ∧
        (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ A.ι) ≫ H = c ∧ endIncl 1 _ ≫ H = a := by
  obtain ⟨g, hgu, hgc, hgq⟩ := exists_square_desc A.ι u c q w hc hu hcq
  have hvert : ∀ b : (Δ[1] ⊗ B : SSet.{u}) _⦋0⦌, b ∈ (endsUnion A.ι).obj (op ⦋0⦌) := fun b => by
    obtain ⟨ε, k, rfl⟩ := exists_endIncl_app_eq b
    exact ((endsUnion.ofEnd A.ι ε).app _ k).2
  obtain ⟨H, hHA, hHa, hHq⟩ :=
    exists_lift_homotopy_one_of_isCartesianEdge (p := q) (endsUnion A.ι) hvert g a w
    (endsUnion.hom_ext _ (fun ε => by
      rw [endIncl_naturality_assoc, hgu, ← Category.assoc _ (endsUnion A.ι).ι, endsUnion.ofEnd_ι,
        hua])
      (by
      rw [endIncl_naturality_assoc, hgc, ← Category.assoc _ (endsUnion A.ι).ι,
        endsUnion.ofCylinder_ι, hca]))
    hgq haq
    (fun k b _ hb => by
      have e : (⟨(Δ[1] ⊗ B : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)).op b,
          hvert _⟩ : (endsUnion A.ι : SSet.{u}) _⦋0⦌) = (endsUnion.ofEnd A.ι 1).app _
            (B.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)).op b.2) :=
        Subtype.ext (Prod.ext (app_const_last_eq_of_notMem_endsUnion A.ι b hb) rfl)
      refine (congrArg (fun z => SSet.IsCartesianEdge q (cylinderEdge g z)) e).mpr ?_
      rw [← cylinderEdge_whiskerLeft, hgu]
      exact hedge _)
  refine ⟨H, hHq, fun ε => ?_, ?_, hHa⟩
  · rw [← endsUnion.ofEnd_ι A.ι ε, whiskerLeft_comp_assoc, hHA, hgu]
  · rw [← endsUnion.ofCylinder_ι A.ι, whiskerLeft_comp_assoc, hHA, hgc]

namespace sectionArrows

variable {q : N ⟶ S} {a b : K ⟶ N}

/-- **Arrows into a section of Cartesian edges lift from their ends**: a family of arrows over
the cylinder on a subobject and over the end `1` extends to the cylinder. -/
theorem exists_lift_of_target [InnerFibration q] (hab : a ≫ q = b ≫ q)
    {B : SSet.{u}} (A : B.Subcomplex)
    (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ sectionArrows q a b) (w : B ⟶ sectionArrows q a b)
    (v : Δ[1] ⊗ B ⟶ K) (hb : ∀ k, SSet.IsCartesianEdge q (b.app _ (cylinderEdge v k))) (hg : g ≫ proj q a b = Δ[1] ◁ A.ι ≫ v)
    (hw : w ≫ proj q a b = endIncl 1 B ≫ v) (hgw : endIncl 1 _ ≫ g = A.ι ≫ w) :
    ∃ l : Δ[1] ⊗ B ⟶ sectionArrows q a b, Δ[1] ◁ A.ι ≫ l = g ∧ endIncl 1 B ≫ l = w ∧
      l ≫ proj q a b = v := by
  obtain ⟨H, hHq, hHu, hHc, hHa⟩ := exists_lift_square_one_of_target A ![v ≫ a, v ≫ b]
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
      change SSet.IsCartesianEdge q (cylinderEdge (v ≫ b) k)
      rw [cylinderEdge_comp]
      exact hb k)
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
