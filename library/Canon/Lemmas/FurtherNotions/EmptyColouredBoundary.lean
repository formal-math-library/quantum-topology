import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.HalfBoxImage
import Canon.Lemmas.HigherCat.LoopingComponentwise

/-!
# The empty bordisms among those with coloured boundary

In a level with a single interval in some direction a family of bordisms with coloured boundary is
empty as soon as one of its members is.

## Main results

* `HigherBord.StableBdryTuple.forall_notMem_of_spatial`: a family with an empty member has no point
  over an interval.
* `FurtherNotions.isComponentwiseMono_unitHom`: the empty bordisms are a union of components there.
-/

open CategoryTheory Opposite Simplicial HigherCat Bundle HigherBord

namespace HigherBord.StableBdryTuple

variable {X : Type} {F : Type} {E : X → Type} [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d m l l' : ℕ} {k : Fin d → ℕ}

/-- With a single interval in the direction `i`, an entry that avoids the outer intervals of the
directions before `i` is empty when a pullback of it is. -/
theorem eq_empty_of_spatial_of_keepsInside {i : Fin d} (hk : k i = 0)
    (p : StableBdryTuple F E n d m k l) {β : Fin m}
    (hout : ∀ z ∈ p.1.2 β, ∀ i' < i, (p.1.1 i').b 0 z.1.1.2.2 ≤ z.1.1.2.1 i' ∧
      z.1.1.2.1 i' ≤ (p.1.1 i').a (Fin.last (k i')) z.1.1.2.2)
    (f : Fin (l' + 1) → Fin (l + 1)) (h : (p.spatial f).1.2 β = ∅) : p.1.2 β = ∅ := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, hσI, hσG⟩ := hr β
  have h0 (v : Fin r → ℝ) : extendZero r v 0 = firstCoord r v := by
    unfold extendZero firstCoord
    split_ifs <;> rfl
  -- the zero vectors of the graph
  have hmem (x) (hx : x ∈ σ.M) : (((x.toInf, (extendZero r 0, 0)),
      σ.total ⟨(x, 0), hx, Submodule.zero_mem _⟩) : GraphInf F E d l) ∈ q.1.2 β :=
    hσG ▸ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
  have hbox (x) (hx : x ∈ σ.M) : (σ.I i).a 0 x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b 0 x.2.2 := by
    have hb := σ.subset_box x hx i
    rw [show Fin.last (k i) = 0 from Fin.ext (by simp [hk])] at hb
    exact ⟨hb.1.le, hb.2.le⟩
  have hmem' (x) (hx : x ∈ σ.M) (h : 0 ≤ firstCoord r x.1) :
      (((x.toInf, (extendZero r 0, 0)), σ.total ⟨(x, 0), hx, Submodule.zero_mem _⟩) :
        GraphInf F E d l) ∈ p.1.2 β := (hG β).superset ⟨hmem x hx, h.trans_eq (h0 x.1).symm⟩
  have hσp : σ.I = p.1.1 := hσI.trans hI
  have htr' (x) (hx : x ∈ σ.M) (hx0 : firstCoord r x.1 = 0) : ∃ v ∈ verticalSpace σ.M x,
      firstCoord r v.1 ≠ 0 ∧ ∀ i' : Fin d, i ≤ i' → v.2 i' = 0 := by
    have hb := hbox x hx
    rw [hσp] at hb
    obtain ⟨z, hz, hzx, hz0, hzi⟩ := (htr β).2 i 0 _ (hmem x hx) ((h0 x.1).trans hx0) hb.1 hb.2
    obtain ⟨⟨⟨y, w⟩, hy, hw⟩, rfl⟩ := hσG.superset hz
    obtain rfl : y = x := Total.toInf_injective hzx
    exact ⟨w, hw, (h0 w.1).symm.trans_ne hz0, hzi⟩
  have hempty := σ.inter_halfSpace_eq_empty i (s := ExtSimplex.map f (ExtSimplex.vertex 0))
    (fun x hx => ⟨0, hbox x hx.1⟩) (fun x hx => hσp ▸ hout _ (hmem' x hx.1 hx.2)) htr'
    (fun x hx hxs => ?_)
  · refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨hz, hz0⟩ := (hG β).subset hz
    obtain ⟨⟨⟨y, w⟩, hy, hw⟩, rfl⟩ := hσG.superset hz
    exact Set.eq_empty_iff_forall_notMem.1 hempty y ⟨hy, hz0.trans_eq (h0 y.1)⟩
  · refine Set.eq_empty_iff_forall_notMem.1 h
      (((extendZero r x.1, x.2.1, ExtSimplex.vertex 0), (extendZero r 0, 0)),
        σ.total ⟨(x, 0), hx.1, Submodule.zero_mem _⟩) ?_
    have hm : GraphInf.map f (((extendZero r x.1, x.2.1, ExtSimplex.vertex 0), (extendZero r 0, 0)),
        σ.total ⟨(x, 0), hx.1, Submodule.zero_mem _⟩) = ((x.toInf, (extendZero r 0, 0)),
          σ.total ⟨(x, 0), hx.1, Submodule.zero_mem _⟩) :=
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl hxs.symm)) rfl) rfl
    change GraphInf.map f _ ∈ p.1.2 β
    rw [hm]
    exact hmem' x hx.1 hx.2

/-- A family of bordisms with coloured boundary with an empty member has no point over an
interval. -/
theorem forall_notMem_of_spatial (p : StableBdryTuple F E n d m k l) {β : Fin m}
    (f : Fin (l' + 1) → Fin (l + 1)) (h : (p.spatial f).1.2 β = ∅) (i : Fin d) (j : Fin (k i + 1))
    {z : GraphInf F E d l} (hz : z ∈ p.1.2 β) :
    ¬((p.1.1 i).a j z.1.1.2.2 < z.1.1.2.1 i ∧ z.1.1.2.1 i < (p.1.1 i).b j z.1.1.2.2) := by
  induction i using WellFounded.induction (wellFounded_lt (α := Fin d)) generalizing z with
  | _ i ih =>
    intro hj
    have hg (a : Fin d) : ∃ (ka : ℕ) (g : Fin (ka + 1) →o Fin (k a + 1)),
        (a = i → ka = 0 ∧ ∀ z, (g z : ℕ) = j) ∧
        (a ≠ i → g 0 = 0 ∧ g (Fin.last ka) = Fin.last _) := by
      by_cases ha : a = i
      · subst ha
        exact ⟨0, ⟨fun _ => j, fun _ _ _ => le_rfl⟩, fun _ => ⟨rfl, fun _ => rfl⟩,
          fun h => absurd rfl h⟩
      · exact ⟨_, OrderHom.id, fun h => absurd h ha, fun _ => ⟨rfl, rfl⟩⟩
    choose ka g hgi hga using hg
    have hgj (z) : g i z = j := Fin.ext ((hgi i rfl).2 z)
    refine Set.eq_empty_iff_forall_notMem.1 ((p.reindex g).eq_empty_of_spatial_of_keepsInside
      (β := β) (hgi i rfl).1 ?_ f ?_) z ⟨hz, fun a => ?_⟩
    · rintro w ⟨hw, -⟩ a ha
      obtain ⟨h0, h1⟩ := hga a ha.ne
      change (p.1.1 a).b (g a 0) _ ≤ _ ∧ _ ≤ (p.1.1 a).a (g a (Fin.last _)) _
      rw [h0, h1]
      have hbox := p.subset_box β hw a
      exact ⟨not_lt.1 fun h => ih a ha 0 hw ⟨hbox.1, h⟩,
        not_lt.1 fun h => ih a ha (Fin.last _) hw ⟨h, hbox.2⟩⟩
    · exact Set.eq_empty_iff_forall_notMem.2 fun w hw =>
        Set.eq_empty_iff_forall_notMem.1 h w hw.1
    · change (p.1.1 a).a (g a 0) _ < _ ∧ _ < (p.1.1 a).b (g a (Fin.last _)) _
      by_cases ha : a = i
      · subst ha
        rwa [hgj, hgj]
      · obtain ⟨h0, h1⟩ := hga a ha
        rw [h0, h1]
        exact p.subset_box β hz a

end HigherBord.StableBdryTuple

namespace FurtherNotions

variable {X : Type} {F : Type} {E : X → Type} [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d : ℕ}

/-- **The empty bordisms are a union of components** in the levels with a single interval in some
direction. -/
theorem isComponentwiseMono_unitHom {M : Fin d → SimplexCategory} {i : Fin d} (hi : M i = ⦋0⦌) :
    IsComponentwiseMono
      (((PBordStrBdryGamma F E n d).map (SegalGamma.unitHom (1 : ℕ))).app (op M)) := by
  refine ⟨fun L p p' h => Subtype.ext (Prod.ext (congrArg (fun t => t.1.1) h)
    (funext fun β : Fin 0 => β.elim0)), fun L s v ⟨w, hw⟩ => ?_⟩
  have hs : s.1.2 = fun _ => ∅ := funext fun β => by
    have h : (StableBdryTuple.spatial v.toOrderHom s).1.2 β = ∅ := by
      refine (congrFun (congrArg (fun t => t.1.2) hw) β).symm.trans ?_
      exact Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0
    refine Set.eq_empty_iff_forall_notMem.2 fun z hz =>
      StableBdryTuple.forall_notMem_of_spatial s _ h i 0 hz ?_
    have hb := StableBdryTuple.subset_box s β hz i
    rwa [show Fin.last (M i).len = 0 from Fin.ext (by simp [hi])] at hb
  refine ⟨StableBdryTuple.gamma (fun _ => 0) s, Subtype.ext (Prod.ext rfl ?_)⟩
  exact (funext fun β => Set.iUnion_eq_empty.2 fun b : Fin 0 => b.elim0).trans hs.symm

end FurtherNotions
