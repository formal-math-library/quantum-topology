import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport

/-!
# Adjoints on a fibre give universal vertical arrows

Let `F : M ⟶ N` be a map over `S`, given by `q : N ⟶ S`, and suppose that the map of fibres over a
vertex `s` has a right adjoint.  An arrow `e : F x ⟶ n` of the fibre over `n` whose transpose
`x ⟶ G n` is invertible is then final, within the fibre, among the vertical arrows out of values
of `F`, over their targets; dually for a left adjoint and vertical arrows into values of `F`
(the fibrewise half of Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main results

* `InfinityCat.vertArrows.isFibrewiseFinalOver_π₁`
* `InfinityCat.vertArrows.isFibrewiseInitialOver_π₀`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MapEdge (component)

variable {M N S X : SSet.{u}}

/-- Invertibility of a composite of classes of edges only depends on the edges. -/
theorem isIso_homMk_comp_congr {p q r p' q' r' : X _⦋0⦌} {a : SSet.Edge p q} {b : SSet.Edge q r}
    {a' : SSet.Edge p' q'} {b' : SSet.Edge q' r'} (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (h : IsIso (Truncated.HomotopyCategory.homMk a.toTruncated ≫
      Truncated.HomotopyCategory.homMk b.toTruncated)) :
    IsIso (Truncated.HomotopyCategory.homMk a'.toTruncated ≫
      Truncated.HomotopyCategory.homMk b'.toTruncated) := by
  obtain rfl : p = p' := a.src_eq.symm.trans ((congrArg _ ha).trans a'.src_eq)
  obtain rfl : q = q' := a.tgt_eq.symm.trans ((congrArg _ ha).trans a'.tgt_eq)
  obtain rfl : r = r' := b.tgt_eq.symm.trans ((congrArg _ hb).trans b'.tgt_eq)
  obtain rfl := SSet.Edge.ext ha
  obtain rfl := SSet.Edge.ext hb
  exact h

/-- The edge of a cylinder read with the interval as the last factor. -/
theorem yonedaEquiv_swap_eq_cylinderEdge {K : SSet.{u}} (H : Δ[1] ⊗ K ⟶ X) (k : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ lift (snd K Δ[1]) (fst K Δ[1]) ≫ H) =
      cylinderEdge H k := by
  rw [cylinderEdge, ← Category.assoc, comp_lift, lift_snd, lift_fst]

/-- The first vertex of a simplex outside the boundary is the vertex `0`. -/
theorem map_const_first_boundary {n m : ℕ} {b : (Δ[n + 1] : SSet.{u}) _⦋m + 1⦌}
    (hb : b ∉ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋m + 1⦌)) (h) :
    (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, h⟩ :
      (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n 0 :=
  Subtype.ext (map_const_zero_eq b hb)

/-- The last vertex of a simplex outside the boundary is the last vertex. -/
theorem map_const_last_boundary {n m : ℕ} {b : (Δ[n + 1] : SSet.{u}) _⦋m + 1⦌}
    (hb : b ∉ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋m + 1⦌)) (h) :
    (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, h⟩ :
      (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n (Fin.last (n + 1)) := by
  have hs : Function.Surjective (stdSimplex.asOrderHom b) := by
    by_contra h'
    exact hb h'
  obtain ⟨l, hl⟩ := hs (Fin.last (n + 1))
  refine Subtype.ext (asOrderHom_injective fun i => le_antisymm (Fin.le_last _) ?_)
  exact hl.ge.trans ((stdSimplex.asOrderHom b).monotone (Fin.le_last l))

namespace vertArrows

/-- The edge of the arrow at a vertex of a family is the edge of the arrow of that vertex. -/
theorem cylinderEdge_whiskerLeft_app {K X₀ X₁ : SSet.{u}} {q : N ⟶ S} {f₀ : X₀ ⟶ N}
    {f₁ : X₁ ⟶ N} {σ : K ⟶ vertArrows q f₀ f₁} (k : K _⦋0⦌) :
    cylinderEdge (arrow σ) k =
      cylinderEdge (arrow (SSet.const (X := Δ[0]) (σ.app _ k))) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← const_comp, arrow_comp, cylinderEdge_whiskerLeft]
  simp

variable {q : N ⟶ S} {F : M ⟶ N} [InnerFibration q] [InnerFibration (F ≫ q)] {s : S _⦋0⦌}

/-- An arrow of the fibre over `s` with invertible transpose is final within the fibre among the
vertical arrows out of values of `F`. -/
theorem isFibrewiseFinalOver_π₁
    (G : (fibre q s : SSet.{u}) ⟶ fibre (F ≫ q) s)
    (η : (fibre (F ≫ q) s : SSet.{u}) ⊗ Δ[1] ⟶ fibre (F ≫ q) s)
    (ε : (fibre q s : SSet.{u}) ⊗ Δ[1] ⟶ fibre q s)
    (hη₀ : ι₀ ≫ η = 𝟙 _) (hη₁ : ι₁ ≫ η = fibreMap F rfl s ≫ G)
    (hε₀ : ι₀ ≫ ε = G ≫ fibreMap F rfl s) (hε₁ : ι₁ ≫ ε = 𝟙 _)
    (htri : ∃ σ : (fibre (F ≫ q) s : SSet.{u}) ⊗ Δ[2] ⟶ fibre q s,
      (_ ◁ stdSimplex.δ 2) ≫ σ = η ≫ fibreMap F rfl s ∧
      (_ ◁ stdSimplex.δ 0) ≫ σ = (fibreMap F rfl s ▷ Δ[1]) ≫ ε ∧
      (_ ◁ stdSimplex.δ 1) ≫ σ = fst _ Δ[1] ≫ fibreMap F rfl s)
    (z : (vertArrows q F (𝟙 N)) _⦋0⦌) {x : (fibre (F ≫ q) s : SSet.{u}) _⦋0⦌}
    {n : (fibre q s : SSet.{u}) _⦋0⦌} (e : Edge ((fibreMap F rfl s).app _ x) n)
    (hx : (π₀ q F (𝟙 N)).app _ z = x.1) (hn : (π₁ q F (𝟙 N)).app _ z = n.1)
    (he : cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0) = e.edge.1)
    (hinv : IsIso
      (Truncated.HomotopyCategory.homMk (component η hη₀ hη₁ x).toTruncated ≫
        Truncated.HomotopyCategory.homMk (e.map G).toTruncated)) :
    IsFibrewiseFinalOver (π₁ q F (𝟙 N)) q z := by
  intro k σ τ hστ hσz hτq
  have hs : q.app _ ((π₁ q F (𝟙 N)).app _ z) = s := by
    rw [hn]
    simpa using congrArg (fun f : (fibre q s : SSet.{u}) ⟶ S => f.app _ n) (fibre_ι_comp q s)
  rw [hs] at hτq
  have hσq : σ ≫ π₀ q F (𝟙 N) ≫ F ≫ q = SSet.const s := by
    rw [← π₁_comp_proj, Category.id_comp, reassoc_of% hστ, hτq, comp_const]
  let swap : (∂Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ (∂Δ[k + 1] : SSet.{u}) :=
    lift (snd _ _) (fst _ _)
  let g : (∂Δ[k + 1] : SSet.{u}) ⟶ fibre (F ≫ q) s := Subcomplex.lift (σ ≫ π₀ q F (𝟙 N))
    (range_le_fibre _ _ _ (by rw [Category.assoc, hσq]))
  let e' : (∂Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ fibre q s := Subcomplex.lift (swap ≫ arrow σ)
    (range_le_fibre _ _ _ (by rw [Category.assoc, arrow_comp_proj, hσq, comp_const, comp_const]))
  let τ' : (Δ[k + 1] : SSet.{u}) ⟶ fibre q s := Subcomplex.lift τ (range_le_fibre _ _ _ hτq)
  have hg : g ≫ (fibre (F ≫ q) s).ι = σ ≫ π₀ q F (𝟙 N) := Subcomplex.lift_ι _ _
  have he' : e' ≫ (fibre q s).ι = swap ≫ arrow σ := Subcomplex.lift_ι _ _
  have hswap₀ : (ι₀ : (∂Δ[k + 1] : SSet.{u}) ⟶ _) ≫ swap = endIncl 0 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  have hswap₁ : (ι₁ : (∂Δ[k + 1] : SSet.{u}) ⟶ _) ≫ swap = endIncl 1 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  have hF : fibreMap F rfl s ≫ (fibre q s).ι = (fibre (F ≫ q) s).ι ≫ F := Subcomplex.lift_ι _ _
  have e₀ : ι₀ ≫ e' = g ≫ fibreMap F rfl s := (cancel_mono (fibre q s).ι).1 (by
    rw [Category.assoc, he', reassoc_of% hswap₀, endIncl_zero_arrow, Category.assoc, hF,
      reassoc_of% hg])
  have e₁ : ι₁ ≫ e' = ∂Δ[k + 1].ι ≫ τ' := (cancel_mono (fibre q s).ι).1 (by
    rw [Category.assoc, he', reassoc_of% hswap₁, endIncl_one_arrow, Category.assoc,
      Subcomplex.lift_ι, Category.comp_id, hστ])
  have hvert : ∀ b : (Δ[k + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[k + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (k + 1) (Nat.succ_pos k)]
    exact Set.mem_univ _
  obtain ⟨g', h', hg', hh', h₀, h₁⟩ := exists_arrow_extension_counit η ε hη₀ hη₁ hε₀ hε₁ htri
    ∂Δ[k + 1] hvert g τ' e' e₀ e₁ fun m b _ hb => by
      refine isIso_homMk_comp_congr ?_ ?_ hinv
      · change _ = SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ g ▷ Δ[1] ≫ η)
        rw [map_const_last_boundary hb (hvert _), lift_whiskerRight_assoc, const_comp]
        refine congrArg (fun v => SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ η))
          (Subtype.ext ?_)
        refine hx.symm.trans ?_
        rw [← hσz]
        exact (congrArg (fun f : (∂Δ[k + 1] : SSet.{u}) ⟶ M => f.app _ _) hg).symm
      · change G.app _ e.edge = SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ e' ≫ G)
        rw [map_const_last_boundary hb (hvert _), ← Category.assoc, SSet.yonedaEquiv_comp]
        refine congrArg (G.app _) (Subtype.ext ?_)
        refine he.symm.trans ?_
        rw [← hσz, ← cylinderEdge_whiskerLeft_app, ← yonedaEquiv_swap_eq_cylinderEdge,
          ← he', ← Category.assoc, SSet.yonedaEquiv_comp]
        rfl
  let swap' : Δ[1] ⊗ (Δ[k + 1] : SSet.{u}) ⟶ Δ[k + 1] ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have hswap' : ∀ (ε : Fin 2), endIncl ε (Δ[k + 1] : SSet.{u}) ≫ swap' =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) := fun ε => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap']
  obtain ⟨l, hl₀, hl₁, hla⟩ := exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N)
    (g' ≫ (fibre (F ≫ q) s).ι) τ (swap' ≫ h' ≫ (fibre q s).ι)
    (by
      rw [reassoc_of% hswap' 0]
      change ι₀ ≫ h' ≫ _ = _
      rw [reassoc_of% h₀, hF, Category.assoc])
    (by
      rw [reassoc_of% hswap' 1]
      change ι₁ ≫ h' ≫ _ = _
      rw [reassoc_of% h₁, Category.comp_id]
      exact Subcomplex.lift_ι _ _)
    (by simp only [Category.assoc, fibre_ι_comp, comp_const])
  refine ⟨l, hom_ext ?_ ?_ ?_, hl₁⟩
  · rw [Category.assoc, hl₀, reassoc_of% hg', hg]
  · rw [Category.assoc, hl₁, hστ]
  · rw [arrow_comp, hla]
    have hsq : (Δ[1] : SSet.{u}) ◁ ∂Δ[k + 1].ι ≫ swap' =
        lift (snd (Δ[1] : SSet.{u}) _) (fst _ _) ≫ ∂Δ[k + 1].ι ▷ Δ[1] := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap']
    rw [reassoc_of% hsq, reassoc_of% hh', he']
    have : lift (snd (Δ[1] : SSet.{u}) (∂Δ[k + 1] : SSet.{u})) (fst _ _) ≫ swap = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
    rw [reassoc_of% this]

/-- An arrow of the fibre over `s` with invertible transpose is initial within the fibre among
the vertical arrows into values of `F`. -/
theorem isFibrewiseInitialOver_π₀
    (L : (fibre q s : SSet.{u}) ⟶ fibre (F ≫ q) s)
    (η : (fibre q s : SSet.{u}) ⊗ Δ[1] ⟶ fibre q s)
    (ε : (fibre (F ≫ q) s : SSet.{u}) ⊗ Δ[1] ⟶ fibre (F ≫ q) s)
    (hη₀ : ι₀ ≫ η = 𝟙 _) (hη₁ : ι₁ ≫ η = L ≫ fibreMap F rfl s)
    (hε₀ : ι₀ ≫ ε = fibreMap F rfl s ≫ L) (hε₁ : ι₁ ≫ ε = 𝟙 _)
    (htri : ∃ σ : (fibre (F ≫ q) s : SSet.{u}) ⊗ Δ[2] ⟶ fibre q s,
      (_ ◁ stdSimplex.δ 2) ≫ σ = (fibreMap F rfl s ▷ Δ[1]) ≫ η ∧
      (_ ◁ stdSimplex.δ 0) ≫ σ = ε ≫ fibreMap F rfl s ∧
      (_ ◁ stdSimplex.δ 1) ≫ σ = fst _ Δ[1] ≫ fibreMap F rfl s)
    (z : (vertArrows q (𝟙 N) F) _⦋0⦌) {x : (fibre (F ≫ q) s : SSet.{u}) _⦋0⦌}
    {n : (fibre q s : SSet.{u}) _⦋0⦌} (e : Edge n ((fibreMap F rfl s).app _ x))
    (hx : (π₁ q (𝟙 N) F).app _ z = x.1) (hn : (π₀ q (𝟙 N) F).app _ z = n.1)
    (he : cylinderEdge (arrow (SSet.const (X := Δ[0]) z)) (stdSimplex.obj₀Equiv.symm 0) = e.edge.1)
    (hinv : IsIso
      (Truncated.HomotopyCategory.homMk (e.map L).toTruncated ≫
        Truncated.HomotopyCategory.homMk (component ε hε₀ hε₁ x).toTruncated)) :
    IsFibrewiseInitialOver (π₀ q (𝟙 N) F) q z := by
  intro k σ τ hστ hσz hτq
  have hs : q.app _ ((π₀ q (𝟙 N) F).app _ z) = s := by
    rw [hn]
    simpa using congrArg (fun f : (fibre q s : SSet.{u}) ⟶ S => f.app _ n) (fibre_ι_comp q s)
  rw [hs] at hτq
  have hσq₀ : σ ≫ π₀ q (𝟙 N) F ≫ q = SSet.const s := by
    rw [reassoc_of% hστ, hτq, comp_const]
  have hσq : σ ≫ π₁ q (𝟙 N) F ≫ F ≫ q = SSet.const s := by
    rw [π₁_comp_proj, Category.id_comp, hσq₀]
  let swap : (∂Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ (∂Δ[k + 1] : SSet.{u}) :=
    lift (snd _ _) (fst _ _)
  let g : (∂Δ[k + 1] : SSet.{u}) ⟶ fibre (F ≫ q) s := Subcomplex.lift (σ ≫ π₁ q (𝟙 N) F)
    (range_le_fibre _ _ _ (by rw [Category.assoc, hσq]))
  let e' : (∂Δ[k + 1] : SSet.{u}) ⊗ Δ[1] ⟶ fibre q s := Subcomplex.lift (swap ≫ arrow σ)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, arrow_comp_proj, Category.id_comp, hσq₀, comp_const, comp_const]))
  let τ' : (Δ[k + 1] : SSet.{u}) ⟶ fibre q s := Subcomplex.lift τ (range_le_fibre _ _ _ hτq)
  have hg : g ≫ (fibre (F ≫ q) s).ι = σ ≫ π₁ q (𝟙 N) F := Subcomplex.lift_ι _ _
  have he' : e' ≫ (fibre q s).ι = swap ≫ arrow σ := Subcomplex.lift_ι _ _
  have hswap₀ : (ι₀ : (∂Δ[k + 1] : SSet.{u}) ⟶ _) ≫ swap = endIncl 0 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  have hswap₁ : (ι₁ : (∂Δ[k + 1] : SSet.{u}) ⟶ _) ≫ swap = endIncl 1 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  have hF : fibreMap F rfl s ≫ (fibre q s).ι = (fibre (F ≫ q) s).ι ≫ F := Subcomplex.lift_ι _ _
  have e₀ : ι₀ ≫ e' = ∂Δ[k + 1].ι ≫ τ' := (cancel_mono (fibre q s).ι).1 (by
    rw [Category.assoc, he', reassoc_of% hswap₀, endIncl_zero_arrow, Category.assoc,
      Subcomplex.lift_ι, Category.comp_id, hστ])
  have e₁ : ι₁ ≫ e' = g ≫ fibreMap F rfl s := (cancel_mono (fibre q s).ι).1 (by
    rw [Category.assoc, he', reassoc_of% hswap₁, endIncl_one_arrow, Category.assoc, hF,
      reassoc_of% hg])
  have hvert : ∀ b : (Δ[k + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[k + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (k + 1) (Nat.succ_pos k)]
    exact Set.mem_univ _
  obtain ⟨g', h', hg', hh', h₀, h₁⟩ := exists_arrow_extension_unit η ε hη₀ hη₁ hε₀ hε₁ htri
    ∂Δ[k + 1] hvert g τ' e' e₀ e₁ fun m b _ hb => by
      refine isIso_homMk_comp_congr ?_ ?_ hinv
      · change L.app _ e.edge = SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ e' ≫ L)
        rw [map_const_first_boundary hb (hvert _), ← Category.assoc, SSet.yonedaEquiv_comp]
        refine congrArg (L.app _) (Subtype.ext ?_)
        refine he.symm.trans ?_
        rw [← hσz, ← cylinderEdge_whiskerLeft_app, ← yonedaEquiv_swap_eq_cylinderEdge,
          ← he', ← Category.assoc, SSet.yonedaEquiv_comp]
        rfl
      · change _ = SSet.yonedaEquiv (lift (SSet.const _) (𝟙 Δ[1]) ≫ g ▷ Δ[1] ≫ ε)
        rw [map_const_first_boundary hb (hvert _), lift_whiskerRight_assoc, const_comp]
        refine congrArg (fun v => SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ ε))
          (Subtype.ext ?_)
        refine hx.symm.trans ?_
        rw [← hσz]
        exact (congrArg (fun f : (∂Δ[k + 1] : SSet.{u}) ⟶ M => f.app _ _) hg).symm
  let swap' : Δ[1] ⊗ (Δ[k + 1] : SSet.{u}) ⟶ Δ[k + 1] ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have hswap' : ∀ (ε : Fin 2), endIncl ε (Δ[k + 1] : SSet.{u}) ≫ swap' =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) := fun ε => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap']
  obtain ⟨l, hl₀, hl₁, hla⟩ := exists_lift (q := q) (f₀ := 𝟙 N) (f₁ := F)
    τ (g' ≫ (fibre (F ≫ q) s).ι) (swap' ≫ h' ≫ (fibre q s).ι)
    (by
      rw [reassoc_of% hswap' 0]
      change ι₀ ≫ h' ≫ _ = _
      rw [reassoc_of% h₀, Category.comp_id]
      exact Subcomplex.lift_ι _ _)
    (by
      rw [reassoc_of% hswap' 1]
      change ι₁ ≫ h' ≫ _ = _
      rw [reassoc_of% h₁, hF, Category.assoc])
    (by simp only [Category.assoc, Category.id_comp, fibre_ι_comp, comp_const, hτq])
  refine ⟨l, hom_ext ?_ ?_ ?_, hl₀⟩
  · rw [Category.assoc, hl₀, hστ]
  · rw [Category.assoc, hl₁, reassoc_of% hg', hg]
  · rw [arrow_comp, hla]
    have hsq : (Δ[1] : SSet.{u}) ◁ ∂Δ[k + 1].ι ≫ swap' =
        lift (snd (Δ[1] : SSet.{u}) _) (fst _ _) ≫ ∂Δ[k + 1].ι ▷ Δ[1] := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap']
    rw [reassoc_of% hsq, reassoc_of% hh', he']
    have : lift (snd (Δ[1] : SSet.{u}) (∂Δ[k + 1] : SSet.{u})) (fst _ _) ≫ swap = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
    rw [reassoc_of% this]

end vertArrows

end InfinityCat
