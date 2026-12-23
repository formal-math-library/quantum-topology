import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Cartesian edges of pairings with nerves

Two maps from a simplex to a nerve that agree on the horn at the last vertex agree, if they send
the last edge to an isomorphism.  So an edge that is Cartesian for a map `q₁` is Cartesian for the
pair of `q₁` and a map to a nerve sending the edge to an isomorphism.

## Main results

* `InfinityCat.nerve_hom_ext_of_lastHorn`.
* `InfinityCat.isCartesianEdge_lift_nerve`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D : Type u} [Category.{0} D]

/-- Maps out of a simplex that agree on the horn at the last vertex agree on the edges that avoid
another vertex. -/
theorem eq_on_edge_of_lastHorn {n : ℕ} {Y : SSet.{u}} {f g : (Δ[n + 2] : SSet.{u}) ⟶ Y}
    (h : Λ[n + 2, Fin.last (n + 2)].ι ≫ f = Λ[n + 2, Fin.last (n + 2)].ι ≫ g)
    (z : (Δ[n + 2] : SSet.{u}) _⦋1⦌) (c : Fin (n + 3)) (hc : c ≠ Fin.last (n + 2))
    (hz : ∀ l, z l ≠ c) : f.app _ z = g.app _ z := by
  have hm : z ∈ (Λ[n + 2, Fin.last (n + 2)] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj _ := by
    rw [mem_horn_iff_notMem_range]
    exact ⟨c, hc, fun ⟨l, hl⟩ => hz l hl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) ⟨z, hm⟩

/-- Maps from a simplex to a nerve that agree on the horn at the last vertex agree, if the image of
the last edge is invertible. -/
theorem nerve_hom_ext_of_lastHorn {n : ℕ} {f g : (Δ[n + 2] : SSet.{u}) ⟶ nerve D}
    (h : Λ[n + 2, Fin.last (n + 2)].ι ≫ f = Λ[n + 2, Fin.last (n + 2)].ι ≫ g)
    (hiso : IsIso ((SSet.yonedaEquiv f).map
      (homOfLE (Fin.le_last (Fin.last (n + 1)).castSucc)))) : f = g := by
  obtain ⟨F, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  obtain ⟨G, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
  rw [Equiv.apply_symm_apply] at hiso
  have edge := eq_on_edge_of_lastHorn h
  refine nerve_hom_ext_of_edges fun z => ?_
  by_cases hz : ∃ c : Fin (n + 3), c ≠ Fin.last (n + 2) ∧ ∀ l, z l ≠ c
  · obtain ⟨c, hc, hzc⟩ := hz
    exact edge z c hc hzc
  push Not at hz
  cases n with
  | succ m =>
    obtain ⟨l₀, h₀⟩ := hz ⟨0, by omega⟩ (by simp [Fin.ext_iff])
    obtain ⟨l₁, h₁⟩ := hz ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    obtain ⟨l₂, h₂⟩ := hz ⟨2, by omega⟩ (by simp [Fin.ext_iff])
    rcases (by decide : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c) l₀ l₁ l₂ with rfl | rfl | rfl
    · exact absurd (h₀.symm.trans h₁) (by simp)
    · exact absurd (h₀.symm.trans h₂) (by simp [Fin.ext_iff])
    · exact absurd (h₁.symm.trans h₂) (by simp [Fin.ext_iff])
  | zero =>
    have e02 := edge (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe 0 2 (by decide))) 1
      (by decide) (fun l => by fin_cases l <;> decide)
    have e12 := edge (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe 1 2 (by decide))) 0
      (by decide) (fun l => by fin_cases l <;> decide)
    have hz' : z = stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe 0 1 (by decide)) := by
      obtain ⟨l₀, h₀⟩ := hz 0 (by decide)
      obtain ⟨l₁, h₁⟩ := hz 1 (by decide)
      have key : z 0 = 0 ∧ z 1 = 1 := by
        refine (by decide : ∀ a b : Fin 3, a ≤ b → (a = 0 ∨ b = 0) → (a = 1 ∨ b = 1) →
          a = 0 ∧ b = 1) _ _ ((stdSimplex.asOrderHom z).monotone (Fin.zero_le (1 : Fin 2))) ?_ ?_
        · rcases (by decide : ∀ l : Fin 2, l = 0 ∨ l = 1) l₀ with rfl | rfl
          exacts [Or.inl h₀, Or.inr h₀]
        · rcases (by decide : ∀ l : Fin 2, l = 0 ∨ l = 1) l₁ with rfl | rfl
          exacts [Or.inl h₁, Or.inr h₁]
      refine SSet.stdSimplex.ext _ _ fun l => ?_
      fin_cases l
      exacts [key.1, key.2]
    subst hz'
    have o0 : F.obj 0 = G.obj 0 := congrArg (fun x => x.obj 0) e02
    have o1 : F.obj 1 = G.obj 1 := congrArg (fun x => x.obj 0) e12
    have o2 : F.obj 2 = G.obj 2 := congrArg (fun x => x.obj 1) e12
    have m02 : F.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
        eqToHom o0 ≫ G.map (homOfLE (by decide)) ≫ eqToHom o2.symm :=
      Functor.congr_hom e02 (homOfLE (Fin.zero_le (1 : Fin 2)))
    have m12 : F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) =
        eqToHom o1 ≫ G.map (homOfLE (by decide)) ≫ eqToHom o2.symm :=
      Functor.congr_hom e12 (homOfLE (Fin.zero_le (1 : Fin 2)))
    refine ComposableArrows.ext₁ o0 o1 ?_
    change F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) =
      eqToHom o0 ≫ G.map (homOfLE (by decide)) ≫ eqToHom o1.symm
    have : IsIso (F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) := hiso
    rw [← cancel_mono (F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))), ← F.map_comp]
    refine Eq.trans m02 ?_
    rw [m12]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← G.map_comp_assoc]
    rfl

/-- An edge Cartesian for `q₁` whose image in a nerve is invertible is Cartesian for the pair. -/
theorem isCartesianEdge_lift_nerve {X S : SSet.{u}} {q₁ : X ⟶ S} {q₂ : X ⟶ nerve D} {e : X _⦋1⦌}
    (he : SSet.IsCartesianEdge q₁ e)
    (hiso : IsIso ((q₂.app _ e).map (homOfLE (Fin.zero_le (1 : Fin 2))))) :
    SSet.IsCartesianEdge (lift q₁ q₂) e := by
  intro n σ₀ τ hσ sq
  obtain ⟨⟨l⟩⟩ := he n σ₀ (τ ≫ fst S (nerve D)) hσ
    ⟨(congrArg (σ₀ ≫ ·) (lift_fst q₁ q₂)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst S (nerve D)) sq.w).trans (Category.assoc _ _ _)))⟩
  have hlast : (l.l ≫ q₂).app _ (stdSimplex.objEquiv.symm
      (SimplexCategory.mkOfLe (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) (Fin.le_last _))) =
        q₂.app _ e := by
    let w := horn.edge.{u} (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
      (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega))
    have hw : w.1 = stdSimplex.objEquiv.symm
        (SimplexCategory.mkOfLe (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) (Fin.le_last _)) :=
      SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
    refine (congrArg ((l.l ≫ q₂).app _) hw.symm).trans (congrArg (q₂.app _) ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op ⦋1⦌)) w).trans hσ
  refine ⟨⟨{ l := l.l, fac_left := l.fac_left, fac_right := ?_ }⟩⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (l.l ≫ ·) (lift_fst q₁ q₂)).trans l.fac_right)
  · rw [Category.assoc, lift_snd]
    refine nerve_hom_ext_of_lastHorn ?_ ?_
    · rw [← Category.assoc, l.fac_left, ← Category.assoc, ← sq.w, Category.assoc, lift_snd]
    · rw [← hlast] at hiso
      rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (l.l ≫ q₂)] at hiso
      exact hiso

end InfinityCat
