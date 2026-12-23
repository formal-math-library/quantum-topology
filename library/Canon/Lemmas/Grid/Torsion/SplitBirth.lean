/-
The collapsed homology of a grid diagram with a small unknot next to an `X`.
-/
import Canon.Lemmas.Grid.Torsion.ArcOp
import Canon.Lemmas.Grid.Torsion.MergedBlockOneX
import Canon.Lemmas.Grid.Torsion.SplitBlock

/-!
# The birth of an unknot next to an `X`

Let `G'` be the grid diagram `G` with a small unknot in the two new columns after the column `c`
and the two new rows below the row of its `X`.  With the right column of the unknot and the old
marks marked, the collapsed homology of `G'` is two copies of that of `G`, included by the chain
maps `Grid.Diagram.splitFst` and `Grid.Diagram.splitSnd`.  In these coordinates the count with
one `X` on the unknot sends `(x, y)` to `(v y, 0)`, and the count with one `X` on the copy of a
union `D` of components of `G` is that of `G` on both copies, plus `v` from the second copy to
the first if `c` lies in `D`.

## Main definitions

* `Grid.Diagram.splitFst`, `Grid.Diagram.splitSnd`: the two inclusions.

## Main results

* `Grid.Diagram.exists_splitBirth`: the equivalence and the operators in its coordinates.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n l l' : ℕ}

/-- Two inclusions and two projections that are inverse to one another are an equivalence with
the product. -/
theorem exists_linearEquiv_prod_of_inverse {k M N : Type*} [Semiring k] [AddCommMonoid M]
    [Module k M] [AddCommMonoid N] [Module k N] {β α : M →ₗ[k] N} {P Q : N →ₗ[k] M}
    (hPβ : P ∘ₗ β = LinearMap.id) (hQβ : Q ∘ₗ β = 0) (hPα : P ∘ₗ α = 0)
    (hQα : Q ∘ₗ α = LinearMap.id) (h : β ∘ₗ P + α ∘ₗ Q = LinearMap.id) :
    ∃ e : (M × M) ≃ₗ[k] N, e.toLinearMap ∘ₗ LinearMap.inl k M M = β ∧
      e.toLinearMap ∘ₗ LinearMap.inr k M M = α ∧ ∀ y, e (P y, Q y) = y := by
  refine ⟨LinearEquiv.ofLinearMap (β.coprod α) (P.prod Q)
    ((LinearMap.coprod_comp_prod β α P Q).trans h) ?_, LinearMap.coprod_inl _ _,
    LinearMap.coprod_inr _ _, fun y => LinearMap.congr_fun h y⟩
  rw [LinearMap.prod_comp]
  refine LinearMap.prod_ext ?_ ?_ <;>
    simp [LinearMap.ext_iff, ← LinearMap.comp_apply, hPβ, hQβ, hPα, hQα]

section Prod

variable {k M N : Type*} [Semiring k] [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
  (e : (M × M) ≃ₗ[k] N) {v : M →ₗ[k] M} {v' F : N →ₗ[k] N}

/-- The value of an equivalence with a product is the sum of those on the two inclusions. -/
theorem apply_prod_eq_add (x y : M) :
    e (x, y) = (e.toLinearMap ∘ₗ LinearMap.inl k M M) x +
      (e.toLinearMap ∘ₗ LinearMap.inr k M M) y := by
  simp [← map_add]

/-- An equivalence with a product carries `v` on both factors to `v'` if both inclusions do. -/
theorem apply_prod_of_comm
    (h1 : (e.toLinearMap ∘ₗ LinearMap.inl k M M) ∘ₗ v =
      v' ∘ₗ (e.toLinearMap ∘ₗ LinearMap.inl k M M))
    (h2 : (e.toLinearMap ∘ₗ LinearMap.inr k M M) ∘ₗ v =
      v' ∘ₗ (e.toLinearMap ∘ₗ LinearMap.inr k M M)) (x y : M) :
    e (v x, v y) = v' (e (x, y)) := by
  rw [apply_prod_eq_add, apply_prod_eq_add e x y, map_add]
  exact congrArg₂ (· + ·) (LinearMap.congr_fun h1 x) (LinearMap.congr_fun h2 y)

/-- An operator killing the first inclusion and carrying the second to `v'` on the first. -/
theorem apply_prod_of_nilpotent (h1 : F ∘ₗ (e.toLinearMap ∘ₗ LinearMap.inl k M M) = 0)
    (h2 : F ∘ₗ (e.toLinearMap ∘ₗ LinearMap.inr k M M) =
      v' ∘ₗ (e.toLinearMap ∘ₗ LinearMap.inl k M M))
    (hv : (e.toLinearMap ∘ₗ LinearMap.inl k M M) ∘ₗ v =
      v' ∘ₗ (e.toLinearMap ∘ₗ LinearMap.inl k M M)) (x y : M) :
    F (e (x, y)) = e (v y, 0) := by
  have e1 : F (e (x, 0)) = 0 := LinearMap.congr_fun h1 x
  have e2 : F (e (0, y)) = e (v y, 0) :=
    (LinearMap.congr_fun h2 y).trans (LinearMap.congr_fun hv y).symm
  rw [show (x, y) = (x, (0 : M)) + (0, y) by simp, map_add, map_add, e1, e2, zero_add]

/-- An operator that is triangular on the two inclusions. -/
theorem apply_prod_of_triangular {f : M →ₗ[k] M} {p : Prop} [Decidable p]
    (h1 : ∀ x, (F ∘ₗ (e.toLinearMap ∘ₗ LinearMap.inl k M M)) x = e (f x, (0 : M →ₗ[k] M) x))
    (h2 : ∀ y, (F ∘ₗ (e.toLinearMap ∘ₗ LinearMap.inr k M M)) y =
      e ((if p then v else 0) y, f y)) (x y : M) :
    F (e (x, y)) = e (f x + (if p then v y else 0), f y) := by
  have e1 : F (e (x, 0)) = e (f x, 0) := h1 x
  have e2 : F (e (0, y)) = e ((if p then v else 0) y, f y) := h2 y
  rw [show (x, y) = (x, (0 : M)) + (0, y) by simp, map_add, map_add, e1, e2, ← map_add]
  split_ifs <;> simp

end Prod

variable (G : Diagram n) (H : Diagram (n + 1)) (c : Fin n)

/-- The inclusion as the first summand. -/
noncomputable def splitFst : Gens n →ₗ[ZMod 2] Gens (n + 2) :=
  stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc ∘ₗ G.blockFst H c

/-- The inclusion as the second summand. -/
noncomputable def splitSnd : Gens n →ₗ[ZMod 2] Gens (n + 2) :=
  stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc ∘ₗ G.blockSnd H c

/-- The old columns of the diagram with the unknot. -/
theorem castSucc_succAbove_succAbove (i : Fin n) :
    c.succ.castSucc.succAbove (c.succ.succAbove i) =
      c.succ.succ.succAbove (c.succ.succAbove i) := by
  have h : c.succ.succAbove i ≠ c.succ := Fin.succAbove_ne _ _
  generalize c.succ.succAbove i = a at h ⊢
  generalize c.succ = k at h ⊢
  unfold Fin.succAbove
  simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, ne_eq] at *
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

variable {H c} (hO : H.O = insertPoint c.succ (G.X c).castSucc G.O)

/-- The sums of marks at the merged block, in the two notations. -/
theorem blockPart_eq_markSum (v : Fin (n + 1) → ℤ) :
    G.blockPart H c v = H.markSum (G.blockMarks c) c.succ v :=
  H.markedOp_add_markedOp _ _ _ v

include hO in
/-- The unknot stands for the blocked square. -/
theorem isSplitBlock_blockMarks :
    IsSplitBlock H (G.blockMarks c) (G.splitUnknot c.succ (G.X c).castSucc false) c.succ
      (G.X c).castSucc :=
  isSplitBlock_splitUnknot G H c.succ (G.X c).castSucc hO

include hO in
/-- The inclusion of the merged block intertwines the counts with one `X` in old columns. -/
theorem oneXOp_image_stabEmbed (D : Finset (Fin n)) (z : Gens (n + 1)) :
    (G.splitUnknot c.succ (G.X c).castSucc false).oneXOp
        (D.image fun i => c.succ.succ.succAbove (c.succ.succAbove i))
        (stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc z) =
      stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc (G.blockOneX H c D z) := by
  rw [oneXOp, Finset.sum_image fun a _ b _ h =>
    Fin.succAbove_right_injective (Fin.succAbove_right_injective h)]
  simp only [blockOneX, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← castSucc_succAbove_succAbove, (G.isSplitBlock_blockMarks hO).countOp_single_stabEmbed
    (Fin.succAbove_ne _ _), blockPart_eq_markSum]

variable {m : Fin (l + 1) → Fin n} {m' : Fin (l' + 1) → Fin (n + 2)}

/-- The marks of the merged block and their columns in the diagram with the unknot. -/
theorem exists_splitMarks
    (hm' : Set.range m' =
      insert c.succ.succ ((fun i => c.succ.succ.succAbove (c.succ.succAbove i)) '' Set.range m)) :
    ∃ m₁ : Fin (l + 1 + 1) → Fin (n + 1),
      Set.range m₁ = insert c.succ (c.succ.succAbove '' Set.range m) ∧ m₁ 0 = c.succ ∧
      (∀ t, ∃ a, c.succ.castSucc.succAbove (m₁ t) = m' a) ∧
      ∀ t, ∃ a, m' t = c.succ.castSucc.succAbove (m₁ a) := by
  refine ⟨Fin.cons c.succ (c.succ.succAbove ∘ m), by rw [Fin.range_cons, Set.range_comp],
    Fin.cons_zero _ _, fun t => ?_, fun t => ?_⟩
  · induction t using Fin.cases with
    | zero =>
      obtain ⟨a, ha⟩ : c.succ.succ ∈ Set.range m' := hm' ▸ Set.mem_insert _ _
      exact ⟨a, by rw [Fin.cons_zero, Fin.succAbove_castSucc_self, ha]⟩
    | succ b =>
      obtain ⟨a, ha⟩ : c.succ.succ.succAbove (c.succ.succAbove (m b)) ∈ Set.range m' :=
        hm' ▸ Set.mem_insert_of_mem _ ⟨m b, ⟨b, rfl⟩, rfl⟩
      exact ⟨a, by rw [Fin.cons_succ, Function.comp_apply, castSucc_succAbove_succAbove, ha]⟩
  · rcases (hm' ▸ Set.mem_range_self t : m' t ∈ insert c.succ.succ _) with h | ⟨_, ⟨b, rfl⟩, h⟩
    · exact ⟨0, by rw [h, Fin.cons_zero, Fin.succAbove_castSucc_self]⟩
    · exact ⟨b.succ, by
        rw [← h, Fin.cons_succ, Function.comp_apply, castSucc_succAbove_succAbove]⟩

variable {m₁ : Fin (l + 1 + 1) → Fin (n + 1)}
  (hm₁ : Set.range m₁ = insert c.succ (c.succ.succAbove '' Set.range m))
  (hold : ∀ t, ∃ a, c.succ.castSucc.succAbove (m₁ t) = m' a)
  (hnew : ∀ t, ∃ a, m' t = c.succ.castSucc.succAbove (m₁ a))

include hold in
/-- Maps that move the variables along the old columns respect the relations. -/
theorem collapseRel_le_comap_split (φ : Gens (n + 1) →ₗ[ZMod 2] Gens (n + 2))
    (h : ∀ i z, φ (mulVar (ZMod 2) _ i z) =
      mulVar (ZMod 2) _ (c.succ.castSucc.succAbove i) (φ z)) :
    collapseRel m₁ ≤ (collapseRel m').comap φ :=
  collapseRel_le_comap_of_exists _ fun t => (hold t).imp fun a ha z => by rw [h, ha]

include hO hm₁ hold hnew in
/-- The two projections: they read off the coordinates of a map through the merged block and are
inverse to the two inclusions. -/
theorem exists_splitProjections :
    ∃ P Q : (G.splitUnknot c.succ (G.X c).castSucc false).collapsedHomology m' →ₗ[ZMod 2]
        G.collapsedHomology m,
      (∀ (W : Gens n →ₗ[ZMod 2] Gens (n + 1))
        (w : G.collapsedHomology m →ₗ[ZMod 2]
          (G.splitUnknot c.succ (G.X c).castSucc false).collapsedHomology m')
        (a b : Module.End (ZMod 2) (G.collapsedHomology m)),
        IsInduced G m (G.splitUnknot c.succ (G.X c).castSucc false) m'
          (stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc ∘ₗ W) w →
        IsInduced G m G m (stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ W) a →
        IsInduced G m G m (stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ
          G.blockPart H c (Pi.single c.succ 1) ∘ₗ W) b → P ∘ₗ w = a ∧ Q ∘ₗ w = b) ∧
      ∀ β α, IsInduced G m (G.splitUnknot c.succ (G.X c).castSucc false) m' (G.splitFst H c) β →
        IsInduced G m (G.splitUnknot c.succ (G.X c).castSucc false) m' (G.splitSnd H c) α →
        β ∘ₗ P + α ∘ₗ Q = LinearMap.id := by
  have hS := G.isSplitBlock_blockMarks hO
  obtain ⟨ψ, L, hψV, -, hLV, hψs, hψd, hL⟩ := hS.exists_inverse
  simp only [← G.blockPart_eq_markSum] at hψd
  set s := stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc with hs
  have hsd : ∀ z, (G.splitUnknot c.succ (G.X c).castSucc false).countOp (ZMod 2) ∅ 0 (s z) =
      s (G.blockPart H c 0 z) := fun z => by
    rw [blockPart_eq_markSum]
    exact hS.countOp_stabEmbed z
  have hsR : collapseRel m₁ ≤ (collapseRel m').comap s :=
    collapseRel_le_comap_split hold s fun i z => stabEmbed_mulVar _ _ _ _ z
  have hψR : collapseRel m' ≤ (collapseRel m₁).comap ψ :=
    collapseRel_le_comap_of_exists _ fun t => (hnew t).imp fun a ha z => by rw [ha, hψV]
  have hLR : collapseRel m' ≤ (collapseRel m').comap L :=
    collapseRel_le_comap_of_exists _ fun t => ⟨t, fun z => by
      obtain ⟨a, ha⟩ := hnew t
      rw [ha, hLV]⟩
  have hπR : collapseRel m₁ ≤ (collapseRel m).comap (stabProj (ZMod 2) c.succ c (G.X c) (m 0)) :=
    G.collapseRel_le_comap_stabProj_block hm₁
  have hKR : collapseRel m₁ ≤ (collapseRel m₁).comap (G.blockPart H c (Pi.single c.succ 1)) :=
    G.collapseRel_le_comap_blockPart _
  obtain ⟨P, hP, -⟩ := (G.splitUnknot c.succ (G.X c).castSucc false).existsUnique_isInduced m' G m
    (stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ ψ) (fun z hz => hπR (hψR hz))
    fun z => by simp only [LinearMap.comp_apply, hψd, G.stabProj_blockPart_zero c hO,
      sub_self, zero_mem]
  obtain ⟨Q, hQ, -⟩ := (G.splitUnknot c.succ (G.X c).castSucc false).existsUnique_isInduced m' G m
    (stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ G.blockPart H c (Pi.single c.succ 1) ∘ₗ ψ)
    (fun z hz => hπR (hKR (hψR hz))) fun z => by
      simp only [LinearMap.comp_apply, hψd, G.blockPart_self_comm_apply hO,
        G.stabProj_blockPart_zero c hO, sub_self, zero_mem]
  refine ⟨P, Q, ?_, fun β α hβ hα => ?_⟩
  · intro W w a b hw ha hb
    constructor
    · refine (hP.comp hw).unique ?_
      convert ha using 1
      exact LinearMap.ext fun u =>
        congrArg (stabProj (ZMod 2) c.succ c (G.X c) (m 0)) (hψs (W u))
    · refine (hQ.comp hw).unique ?_
      convert hb using 1
      exact LinearMap.ext fun u => congrArg (fun z => stabProj (ZMod 2) c.succ c (G.X c) (m 0)
        (G.blockPart H c (Pi.single c.succ 1) z)) (hψs (W u))
  · refine ((hβ.comp hP).add (hα.comp hQ)).eq_of_homotopic isInduced_id
      (H := s ∘ₗ G.blockOp H c (Pi.single c.succ 1, 1) ∘ₗ ψ + L)
      (fun z hz => ?_) fun z => ?_
    · rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      exact add_mem (hsR (G.collapseRel_le_comap_blockOp (H := H) (c := c)
        (Pi.single c.succ 1, 1) (hψR hz))) (hLR hz)
    have h := hsR (G.block_homotopy hO hm₁ (ψ z))
    rw [Submodule.mem_comap] at h
    simp only [map_add, ZModModule.sub_eq_add, ← hsd, ← hψd] at h
    simp only [splitFst, splitSnd, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      map_add, ZModModule.sub_eq_add, ← hs]
    refine (congrArg (· ∈ collapseRel m') ?_).mp h
    have hz' : s (ψ z) = z +
        (L ((G.splitUnknot c.succ (G.X c).castSucc false).countOp (ZMod 2) ∅ 0 z) +
          (G.splitUnknot c.succ (G.X c).castSucc false).countOp (ZMod 2) ∅ 0 (L z)) := by
      rw [add_comm (L _), ← hL z, ← add_assoc, gens_add_self, zero_add]
    rw [hz']
    abel

include hO hm₁ hold hnew in
/-- **The two copies** of the homology, with the coordinates of maps through the merged block. -/
theorem exists_splitEquiv :
    ∃ e : (G.collapsedHomology m × G.collapsedHomology m) ≃ₗ[ZMod 2]
        (G.splitUnknot c.succ (G.X c).castSucc false).collapsedHomology m',
      IsInduced G m (G.splitUnknot c.succ (G.X c).castSucc false) m' (G.splitFst H c)
          (e.toLinearMap ∘ₗ LinearMap.inl _ _ _) ∧
      IsInduced G m (G.splitUnknot c.succ (G.X c).castSucc false) m' (G.splitSnd H c)
          (e.toLinearMap ∘ₗ LinearMap.inr _ _ _) ∧
      ∀ (W : Gens n →ₗ[ZMod 2] Gens (n + 1))
        (w : G.collapsedHomology m →ₗ[ZMod 2]
          (G.splitUnknot c.succ (G.X c).castSucc false).collapsedHomology m')
        (a b : Module.End (ZMod 2) (G.collapsedHomology m)),
        IsInduced G m (G.splitUnknot c.succ (G.X c).castSucc false) m'
          (stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc ∘ₗ W) w →
        IsInduced G m G m (stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ W) a →
        IsInduced G m G m (stabProj (ZMod 2) c.succ c (G.X c) (m 0) ∘ₗ
          G.blockPart H c (Pi.single c.succ 1) ∘ₗ W) b →
        ∀ x, w x = e (a x, b x) := by
  have hs := collapseRel_le_comap_split hold
    (stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc)
    fun i z => stabEmbed_mulVar _ _ _ _ z
  have hsd : ∀ z, (G.splitUnknot c.succ (G.X c).castSucc false).countOp (ZMod 2) ∅ 0
      (stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc z) =
      stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc (G.blockPart H c 0 z) :=
    fun z => by
    rw [blockPart_eq_markSum]
    exact (G.isSplitBlock_blockMarks hO).countOp_stabEmbed z
  obtain ⟨β, hβ, -⟩ := G.existsUnique_isInduced m (G.splitUnknot c.succ (G.X c).castSucc false) m'
    (G.splitFst H c) (fun z hz => hs (G.collapseRel_le_comap_blockFst (H := H) hm₁ hz))
    fun z => by
      simp only [splitFst, LinearMap.comp_apply, hsd, G.blockPart_zero_blockFst hO, sub_self,
        zero_mem]
  obtain ⟨α, hα, -⟩ := G.existsUnique_isInduced m (G.splitUnknot c.succ (G.X c).castSucc false) m'
    (G.splitSnd H c) (fun z hz => hs (G.collapseRel_le_comap_blockSnd (H := H) hm₁ hz))
    fun z => by
      simp only [splitSnd, LinearMap.comp_apply, hsd, G.blockPart_zero_blockSnd hO, sub_self,
        zero_mem]
  obtain ⟨P, Q, hcoord, hsum⟩ := G.exists_splitProjections hO hm₁ hold hnew
  obtain ⟨hPβ, hQβ⟩ := hcoord (G.blockFst H c) β LinearMap.id 0 hβ
    (by
      convert isInduced_id (G := G) (m := m) using 1
      exact LinearMap.ext fun u => G.stabProj_blockFst hO (m 0) u)
    (by
      convert isInduced_zero (G := G) (m := m) (G' := G) (m' := m) using 1
      exact LinearMap.ext fun u => by
        simp only [LinearMap.comp_apply, G.blockPart_self_blockFst, map_zero, LinearMap.zero_apply])
  obtain ⟨hPα, hQα⟩ := hcoord (G.blockSnd H c) α 0 LinearMap.id hα
    (by
      convert isInduced_zero (G := G) (m := m) (G' := G) (m' := m) using 1
      exact LinearMap.ext fun u => G.stabProj_blockSnd (m 0) u)
    (by
      convert isInduced_id (G := G) (m := m) using 1
      exact LinearMap.ext fun u => G.stabProj_blockFst hO (m 0) u)
  obtain ⟨e, heβ, heα, he⟩ := exists_linearEquiv_prod_of_inverse
    hPβ hQβ hPα hQα (hsum β α hβ hα)
  refine ⟨e, ?_, ?_, fun W w a b hw ha hb x => ?_⟩
  · rw [heβ]
    exact hβ
  · rw [heα]
    exact hα
  · obtain ⟨hPw, hQw⟩ := hcoord W w a b hw ha hb
    rw [← hPw, ← hQw, LinearMap.comp_apply, LinearMap.comp_apply]
    exact (he (w x)).symm

include hO hold in
/-- **The unknot.**  Its count with one `X` kills the first copy and carries the second to the
first, times the variable of the unknot. -/
theorem comp_splitInclusions_of_isInduced_pair (hm₁' : m₁ 0 = c.succ)
    (hm₁ : Set.range m₁ = insert c.succ (c.succ.succAbove '' Set.range m))
    {β α : G.collapsedHomology m →ₗ[ZMod 2]
      (G.splitUnknot c.succ (G.X c).castSucc false).collapsedHomology m'}
    (hβ : IsInduced G m _ m' (G.splitFst H c) β) (hα : IsInduced G m _ m' (G.splitSnd H c) α)
    {F : Module.End (ZMod 2) ((G.splitUnknot c.succ (G.X c).castSucc false).collapsedHomology m')}
    (hF : IsInduced (G.splitUnknot c.succ (G.X c).castSucc false) m'
      (G.splitUnknot c.succ (G.X c).castSucc false) m'
      ((G.splitUnknot c.succ (G.X c).castSucc false).oneXOp {c.succ.castSucc, c.succ.succ}) F) :
    F ∘ₗ β = 0 ∧
      F ∘ₗ α = (G.splitUnknot c.succ (G.X c).castSucc false).collapsedVar m' ∘ₗ β := by
  obtain ⟨L, hLV, hL⟩ := (G.isSplitBlock_blockMarks hO).exists_oneXOp_pair_homotopy
  simp only [← G.blockPart_eq_markSum] at hL
  have hLR : collapseRel m₁ ≤ (collapseRel m').comap L := collapseRel_le_comap_split hold L hLV
  obtain ⟨a, ha⟩ := hold 0
  rw [hm₁', Fin.succAbove_castSucc_self] at ha
  constructor
  · refine (hF.comp hβ).eq_of_homotopic isInduced_zero (H := L ∘ₗ G.blockFst H c)
      (fun z hz => hLR (G.collapseRel_le_comap_blockFst (H := H) hm₁ hz)) fun u => ?_
    have h := hL (G.blockFst H c u)
    rw [G.blockPart_self_blockFst, map_zero, map_zero, add_zero,
      G.blockPart_zero_blockFst hO] at h
    simp only [splitFst, LinearMap.comp_apply, LinearMap.zero_apply, sub_zero, h]
    refine (congrArg (· ∈ collapseRel m') (sub_eq_zero.2 (add_comm _ _))).mpr (zero_mem _)
  · refine (hF.comp hα).eq_of_homotopic
      ((isInduced_mulVar_of_comp_eq (i := m' a) (t := a) rfl).comp hβ)
      (H := L ∘ₗ G.blockSnd H c)
      (fun z hz => hLR (G.collapseRel_le_comap_blockSnd (H := H) hm₁ hz)) fun u => ?_
    have h := hL (G.blockSnd H c u)
    rw [show G.blockPart H c (Pi.single c.succ 1) (G.blockSnd H c u) = G.blockFst H c u from rfl,
      G.blockPart_zero_blockSnd hO, stabEmbed_mulVar, Fin.succAbove_castSucc_self] at h
    simp only [splitFst, splitSnd, LinearMap.comp_apply, ← ha, ZModModule.sub_eq_add, h]
    rw [add_comm (L _), gens_add_self]
    exact zero_mem _

include hm₁ hold in
/-- The inclusions carry the common variable to the common variable. -/
theorem comp_collapsedVar_of_isInduced_split {W : Gens n →ₗ[ZMod 2] Gens (n + 1)}
    (hW : ∀ z, W (mulVar (ZMod 2) _ (m 0) z) = mulVar (ZMod 2) _ (c.succ.succAbove (m 0)) (W z))
    {w : G.collapsedHomology m →ₗ[ZMod 2]
      (G.splitUnknot c.succ (G.X c).castSucc false).collapsedHomology m'}
    (hw : IsInduced G m _ m'
      (stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc ∘ₗ W) w) :
    w ∘ₗ G.collapsedVar m =
      (G.splitUnknot c.succ (G.X c).castSucc false).collapsedVar m' ∘ₗ w := by
  obtain ⟨t, ht⟩ : c.succ.succAbove (m 0) ∈ Set.range m₁ :=
    hm₁ ▸ Set.mem_insert_of_mem _ ⟨m 0, ⟨0, rfl⟩, rfl⟩
  obtain ⟨a, ha⟩ := hold t
  refine (hw.comp (G.isInduced_collapsedVar m)).unique ?_
  convert (isInduced_mulVar_of_comp_eq (G := G.splitUnknot c.succ (G.X c).castSucc false)
    (i := m' a) (t := a) rfl).comp hw
    using 1
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, hW, stabEmbed_mulVar, ← ha, ← ht]

include hO in
/-- **The birth of an unknot next to an `X`.**  The collapsed homology of the diagram with the
unknot is two copies of that of `G`; the common variables agree, the count with one `X` on the
unknot is `(x, y) ↦ (v y, 0)` and the counts on the old components are triangular. -/
theorem exists_splitBirth (hB : H.BlockTwo c.succ c (G.X c))
    (hm' : Set.range m' =
      insert c.succ.succ ((fun i => c.succ.succ.succAbove (c.succ.succAbove i)) '' Set.range m))
    (hc : IsInduced G m G m (mulVar (ZMod 2) _ c) (G.collapsedVar m)) :
    ∃ e : (G.collapsedHomology m × G.collapsedHomology m) ≃ₗ[ZMod 2]
        (G.splitUnknot c.succ (G.X c).castSucc false).collapsedHomology m',
      IsInduced G m (G.splitUnknot c.succ (G.X c).castSucc false) m' (G.splitFst H c)
          (e.toLinearMap ∘ₗ LinearMap.inl _ _ _) ∧
      IsInduced G m (G.splitUnknot c.succ (G.X c).castSucc false) m' (G.splitSnd H c)
          (e.toLinearMap ∘ₗ LinearMap.inr _ _ _) ∧
      (∀ x y, e (G.collapsedVar m x, G.collapsedVar m y) =
        (G.splitUnknot c.succ (G.X c).castSucc false).collapsedVar m' (e (x, y))) ∧
      (∀ F, IsInduced (G.splitUnknot c.succ (G.X c).castSucc false) m'
          (G.splitUnknot c.succ (G.X c).castSucc false) m'
          ((G.splitUnknot c.succ (G.X c).castSucc false).oneXOp
            {c.succ.castSucc, c.succ.succ}) F →
        ∀ x y, F (e (x, y)) = e (G.collapsedVar m y, 0)) ∧
      ∀ (D : Finset (Fin n)), ∀ f F,
        IsInduced G m G m (G.oneXOp D) f →
        IsInduced (G.splitUnknot c.succ (G.X c).castSucc false) m'
          (G.splitUnknot c.succ (G.X c).castSucc false) m'
          ((G.splitUnknot c.succ (G.X c).castSucc false).oneXOp
            (D.image fun i => c.succ.succ.succAbove (c.succ.succAbove i))) F →
        ∀ x y, F (e (x, y)) = e (f x + (if c ∈ D then G.collapsedVar m y else 0), f y) := by
  obtain ⟨m₁, hm₁, hm₁0, hold, hnew⟩ := exists_splitMarks hm'
  obtain ⟨e, hβ, hα, hcoord⟩ := G.exists_splitEquiv hO hm₁ hold hnew
  have hvβ := G.comp_collapsedVar_of_isInduced_split hm₁ hold
    (fun z => G.blockFst_mulVar H c (m 0) z) hβ
  have hvα := G.comp_collapsedVar_of_isInduced_split hm₁ hold
    (fun z => G.blockSnd_mulVar H c (m 0) z) hα
  refine ⟨e, hβ, hα, apply_prod_of_comm e hvβ hvα, fun F hF => ?_, fun D f F hf hF => ?_⟩
  · obtain ⟨h1, h2⟩ := G.comp_splitInclusions_of_isInduced_pair hO hold hm₁0 hm₁ hβ hα hF
    exact apply_prod_of_nilpotent e h1 h2 hvβ
  · obtain ⟨h11, h12, h21, h22⟩ := G.isInduced_blockOneX hO hm₁ hB hf hc
    have hW₁ := hF.comp hβ
    have hW₂ := hF.comp hα
    rw [show (G.splitUnknot c.succ (G.X c).castSucc false).oneXOp
          (D.image fun i => c.succ.succ.succAbove (c.succ.succAbove i)) ∘ₗ G.splitFst H c =
        stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc ∘ₗ
          (G.blockOneX H c D ∘ₗ G.blockFst H c) from
      LinearMap.ext fun z => G.oneXOp_image_stabEmbed hO D (G.blockFst H c z)] at hW₁
    rw [show (G.splitUnknot c.succ (G.X c).castSucc false).oneXOp
          (D.image fun i => c.succ.succ.succAbove (c.succ.succAbove i)) ∘ₗ G.splitSnd H c =
        stabEmbed (ZMod 2) c.succ.castSucc c.succ (G.X c).castSucc ∘ₗ
          (G.blockOneX H c D ∘ₗ G.blockSnd H c) from
      LinearMap.ext fun z => G.oneXOp_image_stabEmbed hO D (G.blockSnd H c z)] at hW₂
    exact apply_prod_of_triangular e (hcoord _ _ f 0 hW₁ h11 h21) (hcoord _ _ _ f hW₂ h12 h22)

end Diagram

end Grid
