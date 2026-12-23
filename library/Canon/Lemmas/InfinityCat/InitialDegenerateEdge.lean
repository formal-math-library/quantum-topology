import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.SliceLifting

/-!
# A vertex is the colimit of itself

Let `p : X ⟶ S` be an inner fibration.  A map on `(Λ[1, 0] ⊗ Δ[n]) ∪ (Δ[1] ⊗ ∂Δ[n])`, with
`n ≥ 1`, whose edge over the vertex `0` of `Δ[n]` is `p`-coCartesian extends over
`Δ[1] ⊗ Δ[n]` (`InfinityCat.exists_lift_unionProd_of_edge`): every cell to be attached begins
over the vertex `0`.  So, when the degenerate edge at a vertex `c` is coCartesian over a base
that receives one map from each simplicial set, `c` is the colimit of the diagram with one
vertex and value `c` (`InfinityCat.isColimitCocone_const_of_isCoCartesianEdge`).
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open SSet.Subcomplex (unionProd mem_unionProd_iff Pairing)

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A simplex of `Δ[1] ⊗ Δ[m + 1]` outside `(Λ[1, 0] ⊗ Δ[m + 1]) ∪ (Δ[1] ⊗ ∂Δ[m + 1])` meets
every vertex of `Δ[m + 1]`. -/
theorem exists_snd_eq_of_notMem_unionProd {m d : ℕ}
    (y : (Δ[1] ⊗ Δ[m + 1] : SSet.{u}) _⦋d⦌)
    (hy : y ∉ (unionProd.{u} Λ[1, 0] ∂Δ[m + 1]).obj _) (i : Fin (m + 2)) :
    ∃ j : Fin (d + 1), y.2 j = i := by
  by_contra h
  refine hy ((mem_unionProd_iff _ _ _).2 (Or.inl fun hs => h (hs i)))

/-- A horn at the vertex `0` of positive dimension with coCartesian first edge has a filler. -/
theorem exists_filler_zero_of_edge {e : ℕ} (i : Fin (e + 2)) (hi : i = 0) (he : e ≠ 0)
    (σ₀ : (Λ[e + 1, i] : SSet.{u}) ⟶ X) (τ : Δ[e + 1] ⟶ S) (h : σ₀ ≫ p = Λ[e + 1, i].ι ≫ τ)
    (hedge : ∀ x : (Λ[e + 1, i] : SSet.{u}) _⦋1⦌, x.1 0 = 0 → x.1 1 = 1 →
      IsCoCartesianEdge p (σ₀.app _ x)) :
    ∃ σ : Δ[e + 1] ⟶ X, Λ[e + 1, i].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  subst hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  exact hedge (hornInitialEdge d) rfl rfl d σ₀ τ h rfl

/-- A map on `(Λ[1, 0] ⊗ Δ[m + 1]) ∪ (Δ[1] ⊗ ∂Δ[m + 1])` over a map to the base extends over
`Δ[1] ⊗ Δ[m + 1]` if its edge over the vertex `0` is coCartesian. -/
theorem exists_lift_unionProd_of_edge (hp : InnerFibration p) (m : ℕ)
    (u : (unionProd.{u} Λ[1, 0] ∂Δ[m + 1] : SSet.{u}) ⟶ X) (v : Δ[1] ⊗ Δ[m + 1] ⟶ S)
    (huv : u ≫ p = (unionProd.{u} Λ[1, 0] ∂Δ[m + 1]).ι ≫ v)
    (hedge : IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const (boundaryVertex m 0)) ≫
        unionProd.ι₁ Λ[1, 0] ∂Δ[m + 1] ≫ u))) :
    ∃ l : Δ[1] ⊗ Δ[m + 1] ⟶ X,
      (unionProd.{u} Λ[1, 0] ∂Δ[m + 1]).ι ≫ l = u ∧ l ≫ p = v := by
  let f := (prodStdSimplex.pairingCore.{u} (0 : Fin 1) (m + 1)).pairing.rankFunction
  refine f.exists_lift_of_cells p u v huv fun j c l hl₁ hl₂ ↦ ?_
  have hlv : (c.mapHorn ≫ l) ≫ p = c.horn.ι ≫ c.map ≫ v := by
    rw [Category.assoc, hl₂, Pairing.RankFunction.Cell.mapHorn_ι_assoc]
  by_cases hc : c.index = 0
  swap
  · have : HasLiftingProperty c.horn.ι p :=
      hp.mem _ (horn_ι_mem_innerHornInclusions (Fin.pos_of_ne_zero hc)
        (Fin.lt_last_iff_ne_last.2 (prodStdSimplex.cell_index_ne_last (m + 1) f c)))
    have sq : CommSq (c.mapHorn ≫ l) c.horn.ι p (c.map ≫ v) := ⟨hlv⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine exists_filler_zero_of_edge c.index hc (fun h => ?_) (c.mapHorn ≫ l) (c.map ≫ v) hlv ?_
  · obtain ⟨j₀, hj₀⟩ := exists_snd_eq_of_notMem_unionProd _ c.s.val.notMem 0
    obtain ⟨j₁, hj₁⟩ := exists_snd_eq_of_notMem_unionProd _ c.s.val.notMem (Fin.last _)
    change c.s.val.dim = 0 at h
    have hj : j₀ = j₁ := Fin.ext (by omega)
    rw [hj, hj₁] at hj₀
    exact (Fin.last_pos : (0 : Fin (m + 2)) < Fin.last _).ne' hj₀
  · intro x hx0 hx1
    obtain ⟨w1, w2, w3⟩ :=
      prodStdSimplex.cell_map_app_of_index_eq_zero (m + 1) f c hc x.1 hx0 hx1
    have hzero : (c.map.app _ x.1).2 0 = 0 := by
      obtain ⟨j₀, hj₀⟩ := exists_snd_eq_of_notMem_unionProd _ c.s.val.notMem 0
      have e := congrArg (fun z => z.2 j₀) c.map_app_objEquiv_symm_δ_index
      refine le_antisymm (le_of_le_of_eq ?_ (e.trans hj₀)) (Fin.zero_le _)
      refine (stdSimplex.asOrderHom (SSet.yonedaEquiv c.map).2).monotone ?_
      exact le_of_eq_of_le hx0 (Fin.zero_le _)
    have hk : (c.mapHorn ≫ l).app _ x = SSet.yonedaEquiv
        (lift (𝟙 Δ[1]) (SSet.const (boundaryVertex m 0)) ≫
          unionProd.ι₁ Λ[1, 0] ∂Δ[m + 1] ≫ u) := by
      rw [← hl₁, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, NatTrans.comp_app,
        ConcreteCategory.comp_apply]
      refine congrArg (l.app _) (Subtype.ext ?_)
      change c.map.app _ x.1 = ((lift (𝟙 Δ[1]) (SSet.const (boundaryVertex m 0)) ≫
        unionProd.ι₁ Λ[1, 0] ∂Δ[m + 1]) ≫
          (unionProd.{u} Λ[1, 0] ∂Δ[m + 1]).ι).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))
      refine Prod.ext (stdSimplex.ext _ _ fun i ↦ ?_) (stdSimplex.ext _ _ fun i ↦ ?_)
      · fin_cases i
        · exact w1
        · exact w2
      · fin_cases i
        · exact hzero
        · exact w3.symm.trans hzero
    rw [hk]
    exact hedge

/-- Let the degenerate edge at `c` be coCartesian for an inner fibration `p` to a base that
receives one map from each simplicial set.  Then the constant cocone at `c` on a diagram with
one vertex and its degeneracies is a colimit cocone. -/
theorem isColimitCocone_const_of_isCoCartesianEdge (hp : InnerFibration p)
    (hS : ∀ (Z : SSet.{u}) (f g : Z ⟶ S), f = g) {K : SSet.{u}} (hK : IsTerminal K)
    (c : X _⦋0⦌) (hc : IsCoCartesianEdge p (X.σ 0 c)) :
    IsColimitCocone (SSet.const c : K ⊗ Δ[1] ⟶ X) c := by
  refine ⟨comp_const _ _, fun m σ hσ ↦ ?_⟩
  obtain ⟨G, w, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  -- the cylinder with the two factors exchanged
  let G' : Δ[1] ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ X :=
    lift (lift (hK.from _) (snd _ _)) (fst _ _) ≫ G
  have hG₀ : (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (∂Δ[m + 1] : SSet.{u}) ≫ G' =
      ((Λ[1, 0] : SSet.{u}) ◁ ∂Δ[m + 1].ι) ≫ SSet.const c := by
    have h : (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (∂Δ[m + 1] : SSet.{u}) ≫
        lift (lift (hK.from _) (snd _ _)) (fst _ _) =
        lift (hK.from _) (snd _ _) ≫ (ι₀ : K ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ _) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, Category.assoc, ι₀_fst, Category.comp_id]
        exact CartesianMonoidalCategory.hom_ext _ _ (hK.hom_ext _ _)
          (by rw [Category.assoc, lift_snd, whiskerRight_snd, lift_snd])
      · rw [Category.assoc, lift_snd, whiskerRight_fst, horn_one_zero_ι, comp_const,
          Category.assoc, ι₀_snd, comp_const]
    change _ ≫ lift (lift (hK.from _) (snd _ _)) (fst _ _) ≫ G = _
    rw [← Category.assoc, h, Category.assoc, h₀, comp_const, comp_const, comp_const, comp_const]
  let u := (unionProd.isPushout Λ[1, 0] ∂Δ[m + 1]).desc G'
    (SSet.const c : (Λ[1, 0] : SSet.{u}) ⊗ Δ[m + 1] ⟶ X) hG₀
  have hu₁ : unionProd.ι₁ Λ[1, 0] ∂Δ[m + 1] ≫ u = G' :=
    (unionProd.isPushout Λ[1, 0] ∂Δ[m + 1]).inl_desc _ _ _
  have hu₂ : unionProd.ι₂ Λ[1, 0] ∂Δ[m + 1] ≫ u = SSet.const c :=
    (unionProd.isPushout Λ[1, 0] ∂Δ[m + 1]).inr_desc _ _ _
  obtain ⟨l, hl₁, -⟩ := exists_lift_unionProd_of_edge hp m u
    (SSet.const (p.app _ c)) (hS _ _ _) (by
      rw [hu₁]
      have hv := congrArg (fun s => s.1.1) hσ
      change ((K ◁ SSet.yonedaEquiv.symm (boundaryVertex m 0)) ▷ Δ[1]) ≫ G =
        (fst K Δ[0] ▷ Δ[1]) ≫ SSet.const c at hv
      rw [comp_const, show SSet.yonedaEquiv.symm (boundaryVertex m 0) =
          SSet.const (boundaryVertex.{u} m 0) from
        ((Equiv.eq_symm_apply _).2 (yonedaEquiv_const _)).symm] at hv
      have hG : lift (𝟙 Δ[1]) (SSet.const (boundaryVertex m 0)) ≫ G' =
          lift (lift (hK.from _) (stdSimplex.isTerminalObj₀.from _)) (𝟙 Δ[1]) ≫
            (K ◁ SSet.const (boundaryVertex m 0)) ▷ Δ[1] ≫ G := by
        rw [lift_whiskerRight_assoc, lift_whiskerLeft, comp_const]
        change _ ≫ lift (lift (hK.from _) (snd _ _)) (fst _ _) ≫ G = _
        rw [← Category.assoc, comp_lift, comp_lift, lift_fst, lift_snd, hK.hom_ext (_ ≫ _) _]
      rw [hG, hv, comp_const]
      refine Eq.mpr ?_ hc
      rw [show SSet.yonedaEquiv (SSet.const c : Δ[1] ⟶ X) = X.σ 0 c from
        congrArg (fun g => X.map (Quiver.Hom.op g) c)
          (SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const _ _ 0) _)])
  let j : (∂Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 1] := ∂Δ[m + 1].ι
  have hl₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[m + 1] : SSet.{u})) ≫ l =
      SSet.const c := by
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[m + 1] : SSet.{u})) =
        lift (SSet.const hornZeroVertex) (𝟙 _) ≫ unionProd.ι₂ Λ[1, 0] ∂Δ[m + 1] ≫
          (unionProd.{u} Λ[1, 0] ∂Δ[m + 1]).ι := by
      rw [unionProd.ι₂_ι, lift_whiskerRight, const_comp]
      rfl
    rw [h, Category.assoc, Category.assoc, hl₁, hu₂, comp_const]
  have hl₂ : Δ[1] ◁ j ≫ l = G' := by
    rw [← unionProd.ι₁_ι, Category.assoc, hl₁, hu₁]
  let G'' : (K ⊗ (Δ[m + 1] : SSet.{u})) ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ l
  refine ⟨altSlice.lift G'' (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l) ?_ ?_, ?_⟩
  · change ι₀ ≫ lift _ _ ≫ l = _
    rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst_assoc]
    have h : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (snd K (Δ[m + 1] : SSet.{u})) :
          _ ⟶ Δ[1] ⊗ _) = snd _ _ ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[m + 1] : SSet.{u})) := by
      rw [comp_lift, comp_const, Category.comp_id]
    rw [h, Category.assoc, hl₀, comp_const, comp_const, comp_const]
  · change ι₁ ≫ lift _ _ ≫ l = _
    rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst_assoc, ← Category.assoc (snd _ _), comp_lift,
      comp_const, Category.comp_id]
  · rw [altSlice.comp_lift]
    congr 1
    · have h : (K ◁ j) ▷ Δ[1] ≫ lift (snd _ _) (fst _ _ ≫ snd _ _) =
          lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ Δ[1] ◁ j := by
        rw [comp_lift, lift_whiskerLeft, whiskerRight_snd, whiskerRight_fst_assoc,
          whiskerLeft_snd, Category.assoc]
      have h' : lift (snd (K ⊗ (∂Δ[m + 1] : SSet.{u})) Δ[1]) (fst _ _ ≫ snd _ _) ≫
          lift (lift (hK.from _) (snd _ _)) (fst _ _) = 𝟙 _ := by
        rw [comp_lift, comp_lift, lift_snd, lift_fst]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [lift_fst, Category.id_comp]
          exact CartesianMonoidalCategory.hom_ext _ _ (hK.hom_ext _ _) (lift_snd _ _)
        · rw [lift_snd, Category.id_comp]
      change (K ◁ j) ▷ Δ[1] ≫ lift _ _ ≫ l = G
      rw [← Category.assoc, h, Category.assoc, hl₂]
      change _ ≫ _ ≫ G = G
      rw [← Category.assoc, h', Category.id_comp]
    · change j ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l = w
      have h : j ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ Δ[1] ◁ j := by
        rw [comp_lift, lift_whiskerLeft, comp_const, Category.comp_id, Category.id_comp]
      rw [← Category.assoc, h, Category.assoc, hl₂]
      change _ ≫ _ ≫ G = w
      have h' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (∂Δ[m + 1] : SSet.{u})) ≫
          lift (lift (hK.from _) (snd _ _)) (fst _ _) = lift (hK.from _) (𝟙 _) ≫ ι₁ := by
        rw [comp_lift, comp_lift, lift_snd, lift_fst]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [lift_fst, Category.assoc, ι₁_fst, Category.comp_id]
          exact CartesianMonoidalCategory.hom_ext _ _ (hK.hom_ext _ _) (by simp)
        · rw [lift_snd, Category.assoc, ι₁_snd, comp_const]
      rw [← Category.assoc, h', Category.assoc, h₁, lift_snd_assoc, Category.id_comp]

end InfinityCat
