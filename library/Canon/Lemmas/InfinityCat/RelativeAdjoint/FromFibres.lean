import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Relative right adjoints from right adjoints on the fibres

Let `F : M ⟶ N` be a map of coCartesian fibrations over a quasicategory that preserves
coCartesian edges and has a right adjoint on every fibre.  The counits of the fibres are then
final among the vertical arrows out of values of `F`, so they extend to a section of the vertical
arrows: a right adjoint of `F` relative to the base (Lurie, *Higher algebra*, Proposition
7.3.2.6).

## Main results

* `InfinityCat.vertArrows.exists_vertex`: a vertical edge as a vertex of the vertical arrows.
* `InfinityCat.vertArrows.exists_section_of_fibres`: the section with final values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (component)

variable {M N S : SSet.{u}} {q : N ⟶ S} {F : M ⟶ N}

namespace vertArrows

/-- An edge out of a value of `F` over a degenerate edge, as a vertex of the vertical arrows. -/
theorem exists_vertex (x : M _⦋0⦌) (y : N _⦋0⦌) (a : Edge (F.app _ x) y)
    (ha : q.app _ a.edge = S.σ 0 (q.app _ (F.app _ x))) :
    ∃ z : (vertArrows q F (𝟙 N)) _⦋0⦌, (π₀ q F (𝟙 N)).app _ z = x ∧
      (π₁ q F (𝟙 N)).app _ z = y ∧
      cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0) = a.edge := by
  let H : Δ[1] ⊗ (Δ[0] : SSet.{u}) ⟶ N := fst _ _ ≫ SSet.yonedaEquiv.symm a.edge
  have hend : ∀ ε : Fin 2, endIncl ε (Δ[0] : SSet.{u}) ≫ H =
      SSet.const (N.δ ε.rev a.edge) := fun ε => by
    rw [lift_fst_assoc, SSet.const_comp]
    congr 1
    fin_cases ε
    · exact (δ_one_yonedaEquiv (SSet.yonedaEquiv.symm a.edge)).symm.trans
        (by rw [Equiv.apply_symm_apply]; rfl)
    · exact (δ_zero_yonedaEquiv (SSet.yonedaEquiv.symm a.edge)).symm.trans
        (by rw [Equiv.apply_symm_apply]; rfl)
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N)
    (SSet.const x) (SSet.const y) H
    (by rw [hend, const_comp]; exact congrArg SSet.const a.src_eq)
    (by rw [hend, Category.comp_id]; exact congrArg SSet.const a.tgt_eq)
    (by
      rw [Category.assoc, SSet.yonedaEquiv_symm_comp, ha,
        ← stdSimplex.σ_comp_yonedaEquiv_symm, yonedaEquiv_symm_zero]
      simp)
  have hm : m = SSet.const (SSet.yonedaEquiv m) := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  refine ⟨SSet.yonedaEquiv m, ?_, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hm₀, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, hm₁, SSet.yonedaEquiv_const]
  · rw [← hm, hma, cylinderEdge, ← Category.assoc, lift_fst, Category.id_comp,
      Equiv.apply_symm_apply]

/-- **Relative right adjoints from the fibres.**  If `F` preserves coCartesian edges and has a
right adjoint on each fibre, the vertical arrows out of values of `F` have a section over their
targets with final values. -/
theorem exists_section_of_fibres [Quasicategory S]
    (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    (hfib : ∀ s, ∃ (_ : Quasicategory (fibre (F ≫ q) s : SSet.{u}))
      (_ : Quasicategory (fibre q s : SSet.{u}))
      (G : (⟨(fibre q s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre (F ≫ q) s : SSet.{u}), inferInstance⟩),
      Nonempty (Adjunction (ObjectProperty.homMk (fibreMap F rfl s)) G)) :
    ∃ σ : N ⟶ vertArrows q F (𝟙 N), σ ≫ π₁ q F (𝟙 N) = 𝟙 N ∧
      ∀ n, IsFinalOver (π₁ q F (𝟙 N)) (σ.app _ n) := by
  have := hq.1
  have := hp.1
  have : Quasicategory N := quasicategory_of_innerFibration q
  have := innerFibration_π₁ (q := q) (f₀ := F) (f₁ := 𝟙 N)
  have hval : ∀ n : N _⦋0⦌, ∃ z : (vertArrows q F (𝟙 N)) _⦋0⦌,
      (π₁ q F (𝟙 N)).app _ z = n ∧ IsFinalOver (π₁ q F (𝟙 N)) z := fun n => by
    obtain ⟨_, _, G, ⟨adj⟩⟩ := hfib (q.app _ n)
    obtain ⟨τ, τ₂, τ₀, τ₁⟩ := adj.right_triangle
    let y : (fibre q (q.app _ n) : SSet.{u}) _⦋0⦌ := ⟨n, mem_fibre_of_app_eq (𝟙 _) (by simp)⟩
    let a : Edge ((fibreMap F rfl _).app _ (G.hom.app _ y)) y :=
      component adj.counit adj.ι₀_counit adj.ι₁_counit y
    have hq₁ : q.app _ (a.map (fibre q _).ι).edge = S.σ 0 (q.app _ n) := by
      obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 a.edge.2
      exact hf.symm.trans
        (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => S.map r.op _) (Subsingleton.elim _ _))
    have hs : q.app _ (F.app _ (G.hom.app _ y).1) = q.app _ n :=
      (vertex_mem_fibre_iff _ _ _).1 (G.hom.app _ y).2
    obtain ⟨z, hz₀, hz₁, hza⟩ := exists_vertex (G.hom.app _ y).1 n (a.map (fibre q _).ι)
      (by rw [hs]; exact hq₁)
    refine ⟨z, hz₁, isFinalOver_of_isFibrewiseFinalOver
      (𝒵 := IsTransportEdge (IsCoCartesianEdge (F ≫ q)) (IsCoCartesianEdge q))
      (by
        rw [show π₁ q F (𝟙 N) ≫ q = π₀ q F (𝟙 N) ≫ F ≫ q by
          simpa using π₁_comp_eq (q := q) (f₀ := F) (f₁ := 𝟙 N)]
        exact vertArrows.hasForwardTransport hp.hasForwardTransport
          (by rw [Category.id_comp]; exact hq.hasForwardTransport)
          hq.hasForwardTransport hF fun _ h => h)
      hq.hasForwardTransport
      (fun w => ⟨by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hp.1 _,
        by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hq.1 _⟩)
      (fun _ h => h.2)
      (isFibrewiseFinalOver_π₁ G.hom adj.unit adj.counit adj.ι₀_unit adj.ι₁_unit adj.ι₀_counit
        adj.ι₁_counit adj.left_triangle z a hz₀ hz₁ hza ?_)⟩
    -- the transpose of the counit is the identity, by the triangle at the right adjoint
    obtain ⟨t⟩ := MapEdge.nonempty_compStruct_component (a := G.hom ▷ Δ[1] ≫ adj.unit)
      (b := adj.counit ≫ G.hom) (c := fst _ _ ≫ G.hom)
      (a₀ := by rw [ι₀_comp_assoc, adj.ι₀_unit, Category.comp_id])
      (a₁ := by rw [ι₁_comp_assoc, adj.ι₁_unit])
      (b₀ := by rw [← Category.assoc, adj.ι₀_counit, Category.assoc])
      (b₁ := by rw [← Category.assoc, adj.ι₁_counit, Category.id_comp])
      (c₀ := by rw [ι₀_fst_assoc]) (c₁ := by rw [ι₁_fst_assoc]) τ₂ τ₀ τ₁ y
    have h₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩
    rw [MapEdge.component_fst] at h₁
    have h₂ := h₁.trans (Truncated.HomotopyCategory.homMk_id _)
    refine isIso_homMk_comp_congr ?_ ?_ (@Eq.rec _ _ (fun f _ => IsIso f) inferInstance _ h₂.symm)
    · exact congrArg SSet.yonedaEquiv (by rw [lift_whiskerRight_assoc, SSet.const_comp])
    · exact SSet.yonedaEquiv_comp _ _
  choose m hm hfin using hval
  obtain ⟨σ, hσ, hσπ⟩ := IsFinalOver.exists_extension_vertices (π := π₁ q F (𝟙 N)) m (𝟙 N)
    hm (fun _ b _ => hfin _)
  exact ⟨σ, hσπ, fun n => (hσ n).symm ▸ hfin n⟩

end vertArrows

end InfinityCat
