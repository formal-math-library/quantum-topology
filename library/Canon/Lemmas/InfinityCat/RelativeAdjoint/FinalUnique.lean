import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.RelativeAdjoint.InitialSquare
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Uniqueness of pointwise relatively final maps

Between two maps over a base whose values are final over the base there is a transformation over
the base, and an edge over a degenerate edge between two relatively final vertices is invertible.
So the two maps are naturally equivalent over the base: the values of a relative right adjoint
determine it up to natural equivalence.

## Main results

* `InfinityCat.IsFinalOver.isInvertibleEdge`
* `InfinityCat.exists_cylinder_of_isFinalOver`
* `InfinityCat.areNaturallyEquivalentOver_of_isFinalOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {Z S K T : SSet.{u}} {π : Z ⟶ S}

/-- An edge over a degenerate edge into a relatively final vertex has a partner back over the
same degenerate edge. -/
theorem IsFinalOver.exists_edge_over {x y : Z _⦋0⦌} (hx : IsFinalOver π x)
    (hy : π.app _ y = π.app _ x) :
    ∃ g : Edge y x, π.app _ g.edge = S.σ 0 (π.app _ x) := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one y x
  let τ : Δ[1] ⟶ S := SSet.yonedaEquiv.symm (S.σ 0 (π.app _ x))
  obtain ⟨l, hl, hlτ⟩ := hx 0 σ τ (by
    refine ((boundary_ι_comp_eq_iff (σ ≫ π) τ).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
      comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    fin_cases i
    · exact (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _).trans (congrArg _ h₁.symm)
    · exact (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _).trans
        (hy.symm.trans (congrArg _ h₀.symm))) h₁
  refine ⟨Edge.mk (SSet.yonedaEquiv l) ?_ ?_, ?_⟩
  · rw [(boundary_ι_comp_eq_iff σ l).1 hl 1, yonedaEquiv_zero, comp_app,
      ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    exact h₀
  · rw [(boundary_ι_comp_eq_iff σ l).1 hl 0, yonedaEquiv_zero, comp_app,
      ConcreteCategory.comp_apply, boundary_ι_app_vertex]
    exact h₁
  · exact (SSet.yonedaEquiv_comp l π).symm.trans
      ((congrArg SSet.yonedaEquiv hlτ).trans (SSet.yonedaEquiv.apply_symm_apply _))

/-- A triangle over a degenerate one fills when its last vertex is relatively final. -/
theorem IsFinalOver.nonempty_compStruct {x y z : Z _⦋0⦌} (hz : IsFinalOver π z) {s : S _⦋0⦌}
    (a : Edge x y) (b : Edge y z) (c : Edge x z) (ha : π.app _ a.edge = S.σ 0 s)
    (hb : π.app _ b.edge = S.σ 0 s) (hc : π.app _ c.edge = S.σ 0 s) :
    Nonempty (Edge.CompStruct a b c) := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (X := Z) (n := 0)
    ![SSet.yonedaEquiv.symm b.edge, SSet.yonedaEquiv.symm c.edge,
      SSet.yonedaEquiv.symm a.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k
    all_goals first
      | exact absurd hjk (by decide)
      | simp)
  let τ : Δ[2] ⟶ S := SSet.yonedaEquiv.symm (S.σ 0 (S.σ 0 s))
  have hface : ∀ i : Fin 3, S.δ i (S.σ 0 (S.σ 0 s)) = S.σ 0 s := fun i => by
    fin_cases i
    · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) _
    · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) _
    · exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
        (congrArg _ (δ_comp_σ_succ_apply (i := (0 : Fin 1)) s))
  obtain ⟨l, hl, -⟩ := hz 1 σ τ (by
    refine ((boundary_ι_comp_eq_iff (σ ≫ π) τ).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, hface, ← Category.assoc, hσ, SSet.yonedaEquiv_comp]
    fin_cases i
    · exact hb.symm.trans (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _).symm)
    · exact hc.symm.trans (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _).symm)
    · exact ha.symm.trans (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _).symm))
    (by
      have h := boundary_two_tgt σ 0
      rw [hσ] at h
      simp only [Matrix.cons_val_zero, Equiv.apply_symm_apply, b.tgt_eq] at h
      exact h.symm)
  have h := (boundary_ι_comp_eq_iff σ l).1 hl
  simp only [hσ] at h
  exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv l)
    ((h 2).trans (Equiv.apply_symm_apply _ _)) ((h 0).trans (Equiv.apply_symm_apply _ _))
    ((h 1).trans (Equiv.apply_symm_apply _ _))⟩

/-- An edge over a degenerate edge between two relatively final vertices is invertible. -/
theorem IsFinalOver.isInvertibleEdge {x y : Z _⦋0⦌} (hx : IsFinalOver π x)
    (hy : IsFinalOver π y) (e : Edge x y) (he : π.app _ e.edge = S.σ 0 (π.app _ x)) :
    IsInvertibleEdge e := by
  have hxy : π.app _ y = π.app _ x := by
    rw [← e.tgt_eq]
    exact ((SSet.δ_naturality_apply π 0 e.edge).trans (congrArg _ he)).trans
      (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _)
  obtain ⟨g, hg⟩ := hx.exists_edge_over hxy
  have hid : ∀ z : Z _⦋0⦌, π.app _ (Edge.id z).edge = S.σ 0 (π.app _ z) := fun z =>
    σ_naturality_apply π 0 z
  obtain ⟨c⟩ := hx.nonempty_compStruct e g (Edge.id x) he hg (hid x)
  obtain ⟨d⟩ := hy.nonempty_compStruct g e (Edge.id y) hg he (by rw [hid, hxy])
  exact ⟨g, g, ⟨c⟩, ⟨d⟩⟩

/-- A simplex of `Δ[1]` is constant at `0` when its last vertex is `0`, and the last vertex is
otherwise `1`. -/
theorem eq_const_zero_or_last_eq_one {n : ℕ} (a : (Δ[1] : SSet.{u}) _⦋n⦌) :
    (∀ l, stdSimplex.asOrderHom a l = 0) ∨ stdSimplex.asOrderHom a (Fin.last n) = 1 := by
  by_cases h : stdSimplex.asOrderHom a (Fin.last n) = 0
  · refine Or.inl fun l => le_antisymm ?_ (Fin.zero_le _)
    exact h ▸ (stdSimplex.asOrderHom a).monotone (Fin.le_last l)
  · exact Or.inr (Fin.eq_one_of_ne_zero _ h)

/-- Between two maps, the second with values final over the base, there is a cylinder over any
given one. -/
theorem exists_cylinder_of_isFinalOver {π : Z ⟶ S} (f : Fin 2 → (K ⟶ Z))
    (v : Δ[1] ⊗ K ⟶ S) (hv : ∀ ε, endIncl ε K ≫ v = f ε ≫ π)
    (hf : ∀ k, IsFinalOver π ((f 1).app _ k)) :
    ∃ Φ : Δ[1] ⊗ K ⟶ Z, (∀ ε, endIncl ε K ≫ Φ = f ε) ∧ Φ ≫ π = v := by
  let i : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := (⊥ : K.Subcomplex).ι
  obtain ⟨g, hgf, -⟩ := endsUnion.exists_desc i f
    (snd _ _ ≫ fromBot K Z) fun ε => by ext d z; exact z.2.elim
  have hg : g ≫ π = (endsUnion i).ι ≫ v := endsUnion.hom_ext i
    (fun ε => by rw [← Category.assoc, hgf, ← Category.assoc, endsUnion.ofEnd_ι, hv])
    (by ext d z; exact z.2.2.elim)
  have hvert : ∀ b : (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌, b ∈ (endsUnion i).obj (op ⦋0⦌) := fun b => by
    obtain ⟨ε, a, rfl⟩ := exists_endIncl_eq b
    match ε with
    | 0 => exact Or.inl (Or.inl ⟨a, rfl⟩)
    | 1 => exact Or.inl (Or.inr ⟨a, rfl⟩)
  obtain ⟨Φ, hΦ, hΦπ⟩ := IsFinalOver.exists_extension (π := π) (endsUnion i) hvert g v hg
    fun n b _ hb => by
      let k := K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b.2
      have hlast : stdSimplex.asOrderHom b.1 (Fin.last (n + 1)) = 1 := by
        refine (eq_const_zero_or_last_eq_one b.1).resolve_left fun h => hb (Or.inl (Or.inl
          ⟨b.2, Prod.ext ?_ rfl⟩))
        exact asOrderHom_injective fun l => (h l).symm
      have e : (⟨_, hvert _⟩ : (endsUnion i : SSet.{u}) _⦋0⦌) = (endsUnion.ofEnd i 1).app _ k :=
        Subtype.ext (Prod.ext (asOrderHom_injective fun _ => hlast) rfl :
          (Δ[1] ⊗ K : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b =
            (endIncl 1 K).app _ k)
      refine (congrArg (fun z => IsFinalOver π (g.app _ z)) e).mpr ?_
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hgf 1) (op ⦋0⦌)) k
      exact (congrArg (IsFinalOver π) h).mpr (hf k)
  refine ⟨Φ, fun ε => ?_, hΦπ⟩
  rw [← endsUnion.ofEnd_ι i ε, Category.assoc, hΦ, hgf]

/-- Two maps over the base whose values are final over the base are naturally equivalent over
the base. -/
theorem areNaturallyEquivalentOver_of_isFinalOver [InnerFibration π] {F G : K ⟶ Z}
    (h : F ≫ π = G ≫ π) (hF : ∀ k, IsFinalOver π (F.app _ k))
    (hG : ∀ k, IsFinalOver π (G.app _ k)) : AreNaturallyEquivalentOver π F G := by
  obtain ⟨Φ, hΦ, hΦπ⟩ := exists_cylinder_of_isFinalOver ![F, G] (snd _ _ ≫ F ≫ π)
    (fun ε => by
      fin_cases ε
      · simp [endIncl]
      · simp [endIncl, h]) hG
  let H : K ⊗ Δ[1] ⟶ Z := lift (snd K Δ[1]) (fst K Δ[1]) ≫ Φ
  have hH₀ : ι₀ ≫ H = F := by
    rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
    exact hΦ 0
  have hH₁ : ι₁ ≫ H = G := by
    rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst]
    exact hΦ 1
  have hHπ : H ≫ π = fst K Δ[1] ≫ F ≫ π := by rw [Category.assoc, hΦπ, lift_snd_assoc]
  refine areNaturallyEquivalentOver_of_transformation H hH₀ hH₁ hHπ fun k => ?_
  let c := lift (SSet.const k) (𝟙 Δ[1]) ≫ H
  have hc : ∀ j : Fin 2, c.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      H.app _ (k, stdSimplex.obj₀Equiv.symm j) := fun j => by
    simp only [c, comp_app, ConcreteCategory.comp_apply]
    exact congrArg (H.app _) (Prod.ext (const_app_vertex k (stdSimplex.obj₀Equiv.symm j)) rfl)
  have h₀ : Z.δ 1 (SSet.yonedaEquiv c) = F.app _ k := by
    rw [δ_one_yonedaEquiv, hc, ← hH₀]
    rfl
  have h₁ : Z.δ 0 (SSet.yonedaEquiv c) = G.app _ k := by
    rw [δ_zero_yonedaEquiv, hc, ← hH₁]
    rfl
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk (SSet.yonedaEquiv c) h₀ h₁) rfl
    ((hF k).isInvertibleEdge (hG k) _ (app_component_eq hHπ k))

end InfinityCat
