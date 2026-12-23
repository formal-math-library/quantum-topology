/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Linking.LoopCocycle
import Canon.Lemmas.TopologicalTheories.Rho.Glue.ExtendCochain

/-!
# Coefficient systems on two pieces with a collapse

Let a space be the union of two closed pieces, where a deformation pushes a neighbourhood of the
first piece onto it and keeps the second one in itself.  Coefficient systems on the pieces that
agree on the loops of the common part come from one system of the space, and a system of the space
is known on all loops from its values on the loops of the pieces.

## Main results

* `FurtherTheory.RhoInvariant.exists_glued_system`: the glued system.
* `FurtherTheory.RhoInvariant.eq_on_loops_of_pieces`: loops of the pieces are enough.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology
open SingularSubdivision (IsSmall)
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open FarTopology.Rho FarTopology.Rank.Linking

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {A B : Set X}

/-- A function on the edges that multiplies on the triangles of the two pieces is, after the
collapse, a cocycle on the edges of the two pieces. -/
theorem exists_isGroupCocycle_of_collapse (c : Collapse A B) (b : singularCochain X Γ 1)
    (h : ∀ τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌,
      (∀ t, toMap τ t ∈ A) ∨ (∀ t, toMap τ t ∈ B) →
        b ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) * b ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) =
          b ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ)) :
    ∃ a : singularCochain X Γ 1, IsGroupCocycle a ∧
      ∀ e, (∀ t, toMap e t ∈ A) ∨ (∀ t, toMap e t ∈ B) →
        a e = pullCochain (deformationEnd c.H) b e := by
  obtain ⟨a, ha, hab⟩ := Twisted.exists_cocycle_of_small c.iUnion_interior
    (pullCochain (deformationEnd c.H) b) fun τ hτ => by
      refine h ((TopCat.toSSet.map (TopCat.ofHom (deformationEnd c.H))).app (op ⦋2⦌) τ) ?_
      obtain ⟨V, hV, hτ⟩ := hτ
      rw [range_subset_iff] at hτ
      rcases hV with rfl | hV
      · exact Or.inl fun t => c.mapsU _ (hτ t)
      · obtain rfl : V = B := hV
        exact Or.inr fun t => c.mapsB _ (hτ t)
  exact ⟨a, isGroupCocycle_of_isCocycle ha, fun e he => hab e
    (he.elim c.isSmall_of_forall_mem c.isSmall_of_forall_mem_right)⟩

omit [Group Γ] in
/-- A simplex in the range of an embedding is the image of a simplex. -/
theorem exists_push_eq {V : Type} [TopologicalSpace V] {e : C(V, X)} (he : IsEmbedding e) {n : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (hσ : ∀ t, toMap σ t ∈ range e) :
    ∃ τ, (TopCat.toSSet.map (TopCat.ofHom e)).app (op ⦋n⦌) τ = σ :=
  ⟨ofMap (liftThrough he (toMap σ) hσ), ext_toMap fun t => by
    show e (toMap (ofMap (liftThrough he (toMap σ) hσ)) t) = _
    rw [toMap_ofMap]
    exact apply_liftThrough he _ hσ t⟩

omit [Group Γ] in
/-- An embedding is injective on simplices. -/
theorem push_injective {V : Type} [TopologicalSpace V] {e : C(V, X)} (he : IsEmbedding e) (n : ℕ) :
    Function.Injective ((TopCat.toSSet.map (TopCat.ofHom e)).app (op ⦋n⦌)) := fun _ _ h =>
  ext_toMap fun t => he.injective (congrArg (fun ρ => toMap ρ t) h)

/-- The track of a fixed point has value one. -/
theorem trackValue_of_fixed {a : singularCochain X Γ 1} (ha : IsGroupCocycle a) {H : C(ℝ × X, X)}
    {x : X} (hx : ∀ t, H (t, x) = x) : trackValue a H x = 1 := by
  rw [trackValue, show H.comp ⟨fun t : ℝ => (t, x), by fun_prop⟩ = ContinuousMap.const ℝ x from
    ContinuousMap.ext hx, apply_seg_const ha]

section Glue

variable {V W T : Type} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace T]
  {eV : C(V, X)} {eW : C(W, X)} {iV : C(T, V)} {iW : C(T, W)}

omit [Group Γ] in
/-- Cochains on two embedded pieces that agree on the common part come from one cochain, which has
a given value on the simplices that lie in neither piece. -/
theorem exists_cochain_of_pieces (heV : IsEmbedding eV) (heW : IsEmbedding eW)
    (hiV : IsEmbedding iV) (hi : eV.comp iV = eW.comp iW)
    (hinter : range eV ∩ range eW ⊆ range (eV.comp iV)) {n : ℕ} {u : singularCochain V Γ n}
    {v : singularCochain W Γ n} (h : pullCochain iV u = pullCochain iW v) (z : Γ) :
    ∃ b : singularCochain X Γ n, pullCochain eV b = u ∧ pullCochain eW b = v ∧
      ∀ σ, (¬ ∀ t, toMap σ t ∈ range eV) → (¬ ∀ t, toMap σ t ∈ range eW) → b σ = z := by
  classical
  let b : singularCochain X Γ n := fun e =>
    if h : ∃ e', (TopCat.toSSet.map (TopCat.ofHom eV)).app (op ⦋n⦌) e' = e then u h.choose
    else if h : ∃ e', (TopCat.toSSet.map (TopCat.ofHom eW)).app (op ⦋n⦌) e' = e then v h.choose
    else z
  refine ⟨b, funext fun e => ?_, funext fun e => ?_, fun σ hV hW => ?_⟩
  · have h : ∃ e', (TopCat.toSSet.map (TopCat.ofHom eV)).app (op ⦋n⦌) e' =
      (TopCat.toSSet.map (TopCat.ofHom eV)).app (op ⦋n⦌) e := ⟨e, rfl⟩
    show b _ = _
    simp only [b]
    rw [dif_pos h, push_injective heV n h.choose_spec]
  · have h1 : ∃ e', (TopCat.toSSet.map (TopCat.ofHom eW)).app (op ⦋n⦌) e' =
      (TopCat.toSSet.map (TopCat.ofHom eW)).app (op ⦋n⦌) e := ⟨e, rfl⟩
    by_cases h2 : ∃ e', (TopCat.toSSet.map (TopCat.ofHom eV)).app (op ⦋n⦌) e' =
      (TopCat.toSSet.map (TopCat.ofHom eW)).app (op ⦋n⦌) e
    · obtain ⟨σ, hσ⟩ := exists_push_eq (e := eV.comp iV) (heV.comp hiV)
        (σ := (TopCat.toSSet.map (TopCat.ofHom eW)).app (op ⦋n⦌) e) fun t => by
          refine hinter ⟨?_, mem_range_self (toMap e t)⟩
          obtain ⟨e', he'⟩ := h2
          rw [← he']
          exact mem_range_self (toMap e' t)
      have h3 : (TopCat.toSSet.map (TopCat.ofHom iV)).app (op ⦋n⦌) σ = h2.choose :=
        push_injective heV n (hσ.trans h2.choose_spec.symm)
      have h4 : (TopCat.toSSet.map (TopCat.ofHom iW)).app (op ⦋n⦌) σ = e :=
        push_injective heW n (by rw [← hσ, hi]; rfl)
      show b _ = _
      simp only [b]
      rw [dif_pos h2, ← h3, ← h4]
      exact congrFun h σ
    · show b _ = _
      simp only [b]
      rw [dif_neg h2, dif_pos h1, push_injective heW n h1.choose_spec]
  · simp only [b]
    rw [dif_neg fun ⟨e, he⟩ => hV fun t => he ▸ mem_range_self (toMap e t),
      dif_neg fun ⟨e, he⟩ => hW fun t => he ▸ mem_range_self (toMap e t)]

variable [PathConnectedSpace T]

/-- **The glued system.**  Coefficient systems on two pieces that agree on the loops of their
common part come from a system of the space, which on the second piece is changed by a function
that is one at the base point. -/
theorem exists_glued_system (heV : IsEmbedding eV) (heW : IsEmbedding eW)
    (c : Collapse (range eV) (range eW)) (hc : ∀ x ∈ range eW, ∀ t, c.H (t, x) ∈ range eW)
    (hiV : IsEmbedding iV) (hi : eV.comp iV = eW.comp iW)
    (hinter : range eV ∩ range eW ⊆ range (eV.comp iV)) {aV : singularCochain V Γ 1}
    {aW : singularCochain W Γ 1} (haV : IsGroupCocycle aV) (haW : IsGroupCocycle aW) (x : T)
    (hloop : ∀ γ : Path x x, pullCochain iV aV (ofPath γ) = pullCochain iW aW (ofPath γ)) :
    ∃ (a : singularCochain X Γ 1) (u : W → Γ), IsGroupCocycle a ∧ pullCochain eV a = aV ∧
      pullCochain eW a = Twisted.gauge u aW ∧ u (iW x) = 1 := by
  classical
  have hiW : Function.Injective iW := fun y y' h => hiV.injective <| heV.injective <| by
    rw [← ContinuousMap.comp_apply, ← ContinuousMap.comp_apply, hi, ContinuousMap.comp_apply,
      ContinuousMap.comp_apply, h]
  obtain ⟨g, hgx, hg⟩ := exists_gauge_of_eq_on_loops (isGroupCocycle_pullCochain haW iW)
    (isGroupCocycle_pullCochain haV iV) x hloop
  set U : W → Γ := Function.extend iW g fun _ => 1 with hU
  have hUi : ∀ y, U (iW y) = g y := fun y => hiW.extend_apply _ _ y
  have haW' : IsGroupCocycle (Twisted.gauge U aW) := isGroupCocycle_gauge haW U
  have hag : pullCochain iV aV = pullCochain iW (Twisted.gauge U aW) := funext fun e => by
    rw [hg e, ← hUi, ← hUi]
    rfl
  obtain ⟨b, hbV, hbW, -⟩ := exists_cochain_of_pieces heV heW hiV hi hinter hag 1
  obtain ⟨a, ha, hab⟩ := exists_isGroupCocycle_of_collapse c b fun τ hτ => by
    rcases hτ with hτ | hτ
    · obtain ⟨τ, rfl⟩ := exists_push_eq heV hτ
      have h := isCocycle_of_isGroupCocycle haV τ
      rw [← hbV] at h
      exact h
    · obtain ⟨τ, rfl⟩ := exists_push_eq heW hτ
      have h := isCocycle_of_isGroupCocycle haW' τ
      rw [← hbW] at h
      exact h
  let h : C(ℝ × W, W) := liftThrough heW (c.H.comp ((ContinuousMap.id ℝ).prodMap eW))
    fun p => hc _ (mem_range_self p.2) p.1
  have hh : ∀ t w, eW (h (t, w)) = c.H (t, eW w) := fun t w => apply_liftThrough heW _ _ (t, w)
  have h0 : ∀ w, h (0, w) = w := fun w => heW.injective (by rw [hh, c.zero])
  refine ⟨a, fun w => U w * trackValue (Twisted.gauge U aW) h w, ha, funext fun e => ?_,
    funext fun e => ?_, ?_⟩
  · rw [← hbV]
    refine (hab _ (Or.inl fun t => mem_range_self (toMap e t))).trans (congrArg b ?_)
    exact ext_toMap fun t => c.fixed _ (mem_range_self (toMap e t)) 1
  · have h1 : pullCochain eW a e = pullCochain (deformationEnd h) (Twisted.gauge U aW) e := by
      rw [← hbW]
      refine (hab _ (Or.inr fun t => mem_range_self (toMap e t))).trans (congrArg b ?_)
      exact ext_toMap fun t => (hh 1 (toMap e t)).symm
    have h2 := trackValue_mul haW' h0 e
    rw [h1, eq_inv_mul_iff_mul_eq.2 h2]
    simp only [Twisted.gauge, mul_inv_rev, mul_assoc]
  · show U (iW x) * _ = 1
    rw [hUi, hgx, one_mul]
    refine trackValue_of_fixed haW' fun t => heW.injective ?_
    rw [hh]
    refine c.fixed _ ?_ t
    rw [← ContinuousMap.comp_apply, ← hi]
    exact mem_range_self (iV x)

/-- **Loops of the pieces are enough.**  Two coefficient systems that agree on the loops at a
common point in each of the two pieces agree on all loops there. -/
theorem eq_on_loops_of_pieces [PathConnectedSpace V] [PathConnectedSpace W] (heV : IsEmbedding eV)
    (heW : IsEmbedding eW) (c : Collapse (range eV) (range eW))
    (hc : ∀ x ∈ range eW, ∀ t, c.H (t, x) ∈ range eW) (hi : eV.comp iV = eW.comp iW)
    (hu : range eV ∪ range eW = univ) (hinter : range eV ∩ range eW ⊆ range (eV.comp iV))
    {a a' : singularCochain X Γ 1}
    (ha : IsGroupCocycle a) (ha' : IsGroupCocycle a') (x : T)
    (hV : ∀ γ : Path (iV x) (iV x), pullCochain eV a' (ofPath γ) = pullCochain eV a (ofPath γ))
    (hW : ∀ γ : Path (iW x) (iW x), pullCochain eW a' (ofPath γ) = pullCochain eW a (ofPath γ))
    (γ : Path (eV (iV x)) (eV (iV x))) : a' (ofPath γ) = a (ofPath γ) := by
  classical
  obtain ⟨g, hgx, hg⟩ := exists_gauge_of_eq_on_loops (isGroupCocycle_pullCochain ha eV)
    (isGroupCocycle_pullCochain ha' eV) (iV x) hV
  obtain ⟨g', hgx', hg'⟩ := exists_gauge_of_eq_on_loops (isGroupCocycle_pullCochain ha eW)
    (isGroupCocycle_pullCochain ha' eW) (iW x) hW
  have hs : ∀ {Y : Type} [TopologicalSpace Y] {y z : Y} (δ : Path y z),
      toMap (ofPath δ) (stdSimplex.vertex 0) = y := fun δ => by simp [toMap_ofPath]
  have ht : ∀ {Y : Type} [TopologicalSpace Y] {y z : Y} (δ : Path y z),
      toMap (ofPath δ) (stdSimplex.vertex 1) = z := fun δ => by simp [toMap_ofPath]
  have hgg : ∀ y, g (iV y) = g' (iW y) := fun y => by
    let p := PathConnectedSpace.somePath x y
    have h1 := hg (ofPath (p.map iV.continuous))
    have h2 := hg' (ofPath (p.map iW.continuous))
    have he : (TopCat.toSSet.map (TopCat.ofHom eV)).app (op ⦋1⦌) (ofPath (p.map iV.continuous)) =
        (TopCat.toSSet.map (TopCat.ofHom eW)).app (op ⦋1⦌) (ofPath (p.map iW.continuous)) :=
      ext_toMap fun t => by
        show eV (toMap (ofPath (p.map iV.continuous)) t) =
          eW (toMap (ofPath (p.map iW.continuous)) t)
        rw [toMap_ofPath, toMap_ofPath]
        exact DFunLike.congr_fun hi _
    rw [pullCochain, pullCochain, he, hs, ht, hgx] at h1
    rw [pullCochain, pullCochain, hs, ht, hgx'] at h2
    exact mul_left_cancel (h1.symm.trans h2)
  let G : X → Γ := fun z => if h : z ∈ range eV then g h.choose else
    if h : z ∈ range eW then g' h.choose else 1
  have hGV : ∀ v, G (eV v) = g v := fun v => by
    have h : eV v ∈ range eV := mem_range_self v
    simp only [G]
    rw [dif_pos h, heV.injective h.choose_spec]
  have hGW : ∀ w, G (eW w) = g' w := fun w => by
    by_cases h : eW w ∈ range eV
    · obtain ⟨y, hy⟩ := hinter ⟨h, mem_range_self w⟩
      rw [← hy, ContinuousMap.comp_apply, hGV, hgg]
      rw [hi] at hy
      exact congrArg g' (heW.injective hy)
    · have h' : eW w ∈ range eW := mem_range_self w
      simp only [G]
      rw [dif_neg h, dif_pos h', heW.injective h'.choose_spec]
  have hb := isGroupCocycle_gauge ha G
  -- the systems agree on the edges of the two pieces
  have hA : ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, (∀ t, toMap e t ∈ range eV) →
      a' e = Twisted.gauge G a e := fun e he => by
    obtain ⟨e, rfl⟩ := exists_push_eq heV he
    refine (hg e).trans ?_
    rw [← hGV, ← hGV]
    rfl
  have hB : ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, (∀ t, toMap e t ∈ range eW) →
      a' e = Twisted.gauge G a e := fun e he => by
    obtain ⟨e, rfl⟩ := exists_push_eq heW he
    refine (hg' e).trans ?_
    rw [← hGW, ← hGW]
    rfl
  have htrack : ∀ z, trackValue a' c.H z = trackValue (Twisted.gauge G a) c.H z := fun z => by
    rcases hu.symm.subset (mem_univ z) with hz | hz
    · rw [trackValue_of_fixed ha' (c.fixed z hz), trackValue_of_fixed hb (c.fixed z hz)]
    · refine hB _ fun t => ?_
      rw [seg, affineSimplex, toMap_ofMap]
      exact hc _ hz _
  have key : a' = Twisted.gauge G a := by
    refine (isCocycle_of_isGroupCocycle ha').eq_of_small c.iUnion_interior
      (isCocycle_of_isGroupCocycle hb) fun e he => ?_
    obtain ⟨S, hS, he⟩ := he
    rw [range_subset_iff] at he
    rcases hS with rfl | hS
    · have h1 := trackValue_mul ha' c.zero e
      have h2 := trackValue_mul hb c.zero e
      rw [htrack, htrack, pullCochain, hA ((TopCat.toSSet.map (TopCat.ofHom
        (deformationEnd c.H))).app (op ⦋1⦌) e) fun t => c.mapsU _ (he t)] at h1
      exact mul_right_cancel (h1.symm.trans h2)
    · obtain rfl : S = range eW := hS
      exact hB e he
  rw [key]
  show (G _)⁻¹ * a (ofPath γ) * G _ = _
  rw [hs, ht, hGV, hgx, inv_one, one_mul, mul_one]

end Glue

end FurtherTheory.RhoInvariant

end
