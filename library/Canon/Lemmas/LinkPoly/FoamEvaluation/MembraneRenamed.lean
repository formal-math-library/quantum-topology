/-
Membrane foams over renamed webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRenamed
import Canon.LinkPoly.FoamEvaluation.Membrane

/-!
# Renamed membranes

When a bijection of the plane takes two webs that differ by a square step to two others, the
quadrilateral to the quadrilateral, centre to centre, turning the same way, the membrane foam of
the first step is renamed into that of the second.  The upright bindings keep their orders as the
webs do, and at the sides of the quadrilateral the order depends only on the side of the membrane.

* `GlFoam.isRenamed_membrane`: the renaming.
-/

namespace GlFoam

open Triangulation

variable {π : ℝ × ℝ ≃ ℝ × ℝ}

/-- A positive stretch of the three determinants keeps the right-hand order. -/
theorem rightHandOrder_of_scale {d u v w d' u' v' w' : (ℝ × ℝ) × ℝ} {r : ℝ} (hr : 0 < r)
    (h₁ : det3 d' u' v' = r * det3 d u v) (h₂ : det3 d' v' w' = r * det3 d v w)
    (h₃ : det3 d' w' u' = r * det3 d w u) :
    RightHandOrder d' u' v' w' ↔ RightHandOrder d u v w := by
  simp only [RightHandOrder, h₁, h₂, h₃, mul_pos_iff_of_pos_left hr]

/-- Nonzero numbers of one sign have negatives of one sign. -/
theorem neg_pos_congr {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (h : 0 < x ↔ 0 < y) :
    0 < -x ↔ 0 < -y := by
  rw [neg_pos, neg_pos, ← hx.le_iff_lt, ← hy.le_iff_lt, ← not_lt, ← not_lt, h]

/-- The determinant with a level direction. -/
theorem det3_level (δ x y : ℝ × ℝ) (z w : ℝ) :
    det3 (δ, 0) (x, z) (y, w) = w * det2 δ x - z * det2 δ y := by
  simp only [det3, det2]
  ring

/-- The first is turned from the second by the sign of the other way round, taken from either
end. -/
theorem det2_sub_swap (p q g : ℝ × ℝ) : det2 (p - q) (g - q) = -det2 (q - p) (g - p) := by
  simp only [det2, Prod.fst_sub, Prod.snd_sub]
  ring

/-- A middle lies on the line. -/
theorem det2_sub_middle (p q : ℝ × ℝ) :
    det2 (q - p) ((1 / 2 : ℝ) • (p + q) - p) = 0 := by
  simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul]
  ring

variable {Γ₀ Γ₁ Δ₀ Δ₁ : PlaneWeb} {P Q : Fin 4 → ℝ × ℝ}

/-- In the middle plane the renamed membrane keeps the right-hand order. -/
theorem rightHandOrder_rename_middle (h : IsSquareStep Γ₀ Γ₁ P) (h' : IsSquareStep Δ₀ Δ₁ Q)
    (h₀ : PlaneWeb.IsRenaming π Γ₀ Δ₀) (h₁ : PlaneWeb.IsRenaming π Γ₁ Δ₁)
    (hQ : ∀ j, π (P j) = Q j) (hC : π (quadCentre P) = quadCentre Q)
    (hturn : ∀ j, 0 < det2 (P (j + 1) - P j) (quadCentre P - P j) ↔
      0 < det2 (Q (j + 1) - Q j) (quadCentre Q - Q j))
    {p q : ℝ × ℝ} (hpq : ∃ x, unionTail Γ₀ Γ₁ x = p ∧ unionHead Γ₀ Γ₁ x = q)
    {i : MembraneFanIndex Γ₀ Γ₁} {j : Fin 4}
    (hij : s(fanCorner Γ₀ Γ₁ P i j, fanCorner Γ₀ Γ₁ P i (j + 1)) =
      s((p, (1 / 2 : ℝ)), (q, 1 / 2)))
    {b c : Fin (membraneSize Γ₀ Γ₁) × Fin 3}
    (habc : RightHandThree (membraneVertex Γ₀ Γ₁ P) (membraneLabel Γ₀ Γ₁)
      (rimSide Γ₀ Γ₁ i j) b c) :
    RightHandOrder
      (planeMap π (tail (membraneVertex Γ₀ Γ₁ P) (rimSide Γ₀ Γ₁ i j)) -
        planeMap π (head (membraneVertex Γ₀ Γ₁ P) (rimSide Γ₀ Γ₁ i j)))
      (planeMap π (membraneVertex Γ₀ Γ₁ P (rimSide Γ₀ Γ₁ i j).1 ((rimSide Γ₀ Γ₁ i j).2 + 2)) -
        planeMap π (head (membraneVertex Γ₀ Γ₁ P) (rimSide Γ₀ Γ₁ i j)))
      (planeMap π (membraneVertex Γ₀ Γ₁ P b.1 (b.2 + 2)) -
        planeMap π (head (membraneVertex Γ₀ Γ₁ P) (rimSide Γ₀ Γ₁ i j)))
      (planeMap π (membraneVertex Γ₀ Γ₁ P c.1 (c.2 + 2)) -
        planeMap π (head (membraneVertex Γ₀ Γ₁ P) (rimSide Γ₀ Γ₁ i j))) := by
  classical
  set V := membraneVertex Γ₀ Γ₁ P with hV
  set a := rimSide Γ₀ Γ₁ i j with ha
  have hmem := mem_sidesAlong_middle h hpq hij
  -- one of the three lies in the membrane
  obtain ⟨k, hk⟩ : ∃ k, s(P k, P (k + 1)) = s(p, q) := by
    by_contra hno
    push Not at hno
    have hsub : ∀ x y, x ∈ sidesAlong V a → y ∈ sidesAlong V a →
        (∀ e, x = rimSide Γ₀ Γ₁ (Sum.inl e) 2 → ∀ e', y ≠ rimSide Γ₀ Γ₁ (Sum.inl e') 2) →
        (∀ e, x = rimSide Γ₀ Γ₁ (Sum.inr (Sum.inl e)) 2 →
          ∀ e', y ≠ rimSide Γ₀ Γ₁ (Sum.inr (Sum.inl e')) 2) →
        ∀ z ∈ sidesAlong V a, z = x ∨ z = y := by
      intro x y hx hy hxy hxy' z hz
      rcases (hmem x).1 hx with ⟨e₁, t₁, u₁, rfl⟩ | ⟨e₁, t₁, u₁, rfl⟩ | ⟨l, hl, -⟩ <;>
        rcases (hmem y).1 hy with ⟨e₂, t₂, u₂, rfl⟩ | ⟨e₂, t₂, u₂, rfl⟩ | ⟨l, hl, -⟩ <;>
        rcases (hmem z).1 hz with ⟨e₃, t₃, u₃, rfl⟩ | ⟨e₃, t₃, u₃, rfl⟩ | ⟨l, hl, -⟩ <;>
        first
          | exact absurd hl (hno _)
          | exact absurd rfl (hxy _ rfl _)
          | exact absurd rfl (hxy' _ rfl _)
          | exact Or.inl (by rw [Γ₀.eq_of_ends (e := e₃) (e' := e₁) (by rw [t₁, u₁, t₃, u₃])])
          | exact Or.inr (by rw [Γ₀.eq_of_ends (e := e₃) (e' := e₂) (by rw [t₂, u₂, t₃, u₃])])
          | exact Or.inl (by rw [Γ₁.eq_of_ends (e := e₃) (e' := e₁) (by rw [t₁, u₁, t₃, u₃])])
          | exact Or.inr (by rw [Γ₁.eq_of_ends (e := e₃) (e' := e₂) (by rw [t₂, u₂, t₃, u₃])])
    have hs := habc.sides
    have hA : a ∈ sidesAlong V a := by rw [hs]; simp
    have hB : b ∈ sidesAlong V a := by rw [hs]; simp
    have hD : c ∈ sidesAlong V a := by rw [hs]; simp
    have hkind : ∀ x y, x ∈ sidesAlong V a → y ∈ sidesAlong V a → x ≠ y →
        (∀ e, x = rimSide Γ₀ Γ₁ (Sum.inl e) 2 → ∀ e', y ≠ rimSide Γ₀ Γ₁ (Sum.inl e') 2) ∧
          ∀ e, x = rimSide Γ₀ Γ₁ (Sum.inr (Sum.inl e)) 2 →
            ∀ e', y ≠ rimSide Γ₀ Γ₁ (Sum.inr (Sum.inl e')) 2 := by
      intro x y hx hy hne
      refine ⟨fun e he e' he' => hne ?_, fun e he e' he' => hne ?_⟩ <;> subst he he'
      · rcases (hmem _).1 hx with ⟨e₁, t₁, u₁, q₁⟩ | ⟨_, _, _, q₁⟩ | ⟨_, _, q₁⟩ <;>
          obtain ⟨r₁, -⟩ := rimSide_injective q₁ <;> cases r₁
        rcases (hmem _).1 hy with ⟨e₂, t₂, u₂, q₂⟩ | ⟨_, _, _, q₂⟩ | ⟨_, _, q₂⟩ <;>
          obtain ⟨r₂, -⟩ := rimSide_injective q₂ <;> cases r₂
        rw [Γ₀.eq_of_ends (e := e) (e' := e') (by rw [t₁, u₁, t₂, u₂])]
      · rcases (hmem _).1 hx with ⟨_, _, _, q₁⟩ | ⟨e₁, t₁, u₁, q₁⟩ | ⟨_, _, q₁⟩ <;>
          obtain ⟨r₁, -⟩ := rimSide_injective q₁ <;> cases r₁
        rcases (hmem _).1 hy with ⟨_, _, _, q₂⟩ | ⟨e₂, t₂, u₂, q₂⟩ | ⟨_, _, q₂⟩ <;>
          obtain ⟨r₂, -⟩ := rimSide_injective q₂ <;> cases r₂
        rw [Γ₁.eq_of_ends (e := e) (e' := e') (by rw [t₁, u₁, t₂, u₂])]
    rcases hsub a b hA hB (hkind a b hA hB habc.ne_ab).1 (hkind a b hA hB habc.ne_ab).2 c hD with
      hc | hc
    · exact habc.ne_ac hc.symm
    · exact habc.ne_bc hc.symm
  set D := det2 (q - p) (quadCentre P - p) with hD
  set D' := det2 (π q - π p) (π (quadCentre P) - π p) with hD'
  have hsign : D ≠ 0 ∧ D' ≠ 0 ∧ (0 < D ↔ 0 < D') := by
    rw [hD, hD', hC]
    rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hQ, hQ]
    · exact ⟨h.turn_ne_zero k, h'.turn_ne_zero k, hturn k⟩
    · rw [det2_sub_swap (P k), det2_sub_swap (Q k)]
      exact ⟨neg_ne_zero.2 (h.turn_ne_zero k), neg_ne_zero.2 (h'.turn_ne_zero k),
        neg_pos_congr (h.turn_ne_zero k) (h'.turn_ne_zero k) (hturn k)⟩
  have hr : 0 < D' / D := by
    rcases lt_or_gt_of_ne hsign.1 with hd | hd
    · exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 fun hh =>
        absurd (hsign.2.2.2 hh) hd.le.not_gt) hsign.2.1) hd
    · exact div_pos (hsign.2.2.1 hd) hd
  have hthird : ∀ x ∈ sidesAlong V a, ∃ (g : ℝ × ℝ) (z l : ℝ), V x.1 (x.2 + 2) = (g, z) ∧
      det2 (q - p) (g - p) = l * D ∧ det2 (π q - π p) (π g - π p) = l * D' := by
    intro x hx
    rcases (hmem x).1 hx with ⟨e, ht, hh, rfl⟩ | ⟨e, ht, hh, rfl⟩ | ⟨l, -, rfl⟩
    · refine ⟨Γ₀.segmentMiddle e, (0 + 1 / 2) / 2, 0, ?_, ?_, ?_⟩
      · rw [hV, (ends_rimSide P _ _).2.2]
        simp [fanCentre, PlaneWeb.segmentMiddle, add_comm]
      · rw [PlaneWeb.segmentMiddle, ht, hh, det2_sub_middle, zero_mul]
      · rw [h₀.middle, ht, hh, det2_sub_middle, zero_mul]
    · refine ⟨Γ₁.segmentMiddle e, (1 + 1 / 2) / 2, 0, ?_, ?_, ?_⟩
      · rw [hV, (ends_rimSide P _ _).2.2]
        rfl
      · rw [PlaneWeb.segmentMiddle, ht, hh, det2_sub_middle, zero_mul]
      · rw [h₁.middle, ht, hh, det2_sub_middle, zero_mul]
    · exact ⟨quadCentre P, 1 / 2, 1, by rw [hV, (ends_rimSide P _ _).2.2]; rfl,
        (one_mul D).symm, (one_mul D').symm⟩
  obtain ⟨ga, za, la, ea, da, da'⟩ := hthird a (by rw [habc.sides]; simp)
  obtain ⟨gb, zb, lb, eb, db, db'⟩ := hthird b (by rw [habc.sides]; simp)
  obtain ⟨gc, zc, lc, ec, dc, dc'⟩ := hthird c (by rw [habc.sides]; simp)
  have ho := habc.order
  rw [ea, eb, ec] at ho ⊢
  have hends : s(tail V a, head V a) = s((p, (1 / 2 : ℝ)), (q, 1 / 2)) := by
    rw [hV, ha, (ends_rimSide P i j).1, (ends_rimSide P i j).2.1]
    exact hij
  rcases Sym2.eq_iff.1 hends with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
  · rw [ht, hh] at ho
    rw [ht, hh]
    simp only [planeMap_apply, Prod.mk_sub_mk, sub_self] at ho ⊢
    refine (rightHandOrder_of_scale hr ?_ ?_ ?_).2 ho <;>
    · simp only [det3_level, det2_sub_swap, da, db, dc, da', db', dc']
      field_simp [hsign.1]

/-- The bijection of the triangles of the membrane foams. -/
noncomputable def membraneTriangleEquiv (σ₀ : Fin Γ₀.numEdges ≃ Fin Δ₀.numEdges)
    (σ₁ : Fin Γ₁.numEdges ≃ Fin Δ₁.numEdges) :
    Fin (membraneSize Γ₀ Γ₁) ≃ Fin (membraneSize Δ₀ Δ₁) :=
  appendEquiv (finProdFinEquiv.symm.trans ((Equiv.prodCongr σ₀ (Equiv.refl _)).trans
      finProdFinEquiv))
    (appendEquiv (finProdFinEquiv.symm.trans ((Equiv.prodCongr σ₁ (Equiv.refl _)).trans
      finProdFinEquiv)) (Equiv.refl (Fin 4)))

/-- The bijection takes the fans onto the fans of the images. -/
theorem membraneTriangleEquiv_fan (σ₀ : Fin Γ₀.numEdges ≃ Fin Δ₀.numEdges)
    (σ₁ : Fin Γ₁.numEdges ≃ Fin Δ₁.numEdges) (i : MembraneFanIndex Γ₀ Γ₁) (j : Fin 4) :
    membraneTriangleEquiv σ₀ σ₁ (membraneFan Γ₀ Γ₁ i j) =
      membraneFan Δ₀ Δ₁ (Sum.map σ₀ (Sum.map σ₁ id) i) j := by
  rcases i with e | e | u <;>
    simp [membraneTriangleEquiv, membraneFan]

/-- Matched triangles have matched sides along their edges. -/
theorem sidesAlong_map_equiv {T T' : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}
    {vertex' : Fin T' → Fin 3 → (ℝ × ℝ) × ℝ} (tri : Fin T ≃ Fin T')
    (hv : ∀ t k, vertex' (tri t) k = planeMap π (vertex t k)) (s : Fin T × Fin 3) :
    sidesAlong vertex' (tri s.1, s.2) =
      (sidesAlong vertex s).map (Equiv.prodCongr tri (Equiv.refl _)).toEmbedding := by
  have ht : IsTransport vertex id vertex' id tri (planeMap π) :=
    ⟨tri.injective, (planeMap π).injective, hv, fun _ => rfl⟩
  ext ⟨t, k⟩
  obtain ⟨t, rfl⟩ := tri.surjective t
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply,
    Equiv.refl_symm, Equiv.refl_apply]
  exact ht.edge_map_eq_iff (t, k) s

/-- **Renamed membranes.**  The membrane foam of a square step is renamed into that of the
renamed step. -/
theorem isRenamed_membrane (h : IsSquareStep Γ₀ Γ₁ P) (h' : IsSquareStep Δ₀ Δ₁ Q)
    (h₀ : PlaneWeb.IsRenaming π Γ₀ Δ₀) (h₁ : PlaneWeb.IsRenaming π Γ₁ Δ₁)
    (hQ : ∀ j, π (P j) = Q j) (hC : π (quadCentre P) = quadCentre Q)
    (hturn : ∀ j, 0 < det2 (P (j + 1) - P j) (quadCentre P - P j) ↔
      0 < det2 (Q (j + 1) - Q j) (quadCentre Q - Q j)) :
    IsRenamed π (FoamBetween.membrane h).toDecoratedFoam
      (FoamBetween.membrane h').toDecoratedFoam := by
  classical
  -- the bijections of the segments
  have hσ : ∀ {Γ Δ : PlaneWeb}, PlaneWeb.IsRenaming π Γ Δ → ∃ σ : Fin Γ.numEdges ≃ Fin Δ.numEdges,
      ∀ e, Δ.tail (σ e) = π (Γ.tail e) ∧ Δ.head (σ e) = π (Γ.head e) ∧
        Δ.thickness (σ e) = Γ.thickness e := by
    intro Γ Δ hr
    choose f hf using hr.exists_image
    refine ⟨Equiv.ofBijective f ⟨fun e e' he => Γ.eq_of_ends ?_, fun e' => ?_⟩, hf⟩
    · rw [π.injective ((hf e).1.symm.trans ((congrArg Δ.tail he).trans (hf e').1)),
        π.injective ((hf e).2.1.symm.trans ((congrArg Δ.head he).trans (hf e').2.1))]
    · obtain ⟨e, ht, hh, -⟩ := hr.exists_preimage e'
      exact ⟨e, Δ.eq_of_ends (by rw [(hf e).1, (hf e).2.1, ht, hh])⟩
  obtain ⟨σ₀, hσ₀⟩ := hσ h₀
  obtain ⟨σ₁, hσ₁⟩ := hσ h₁
  set V := membraneVertex Γ₀ Γ₁ P with hVdef
  set V' := membraneVertex Δ₀ Δ₁ Q with hV'def
  set tri := membraneTriangleEquiv σ₀ σ₁ with htri
  have hcorner : ∀ i j, fanCorner Δ₀ Δ₁ Q (Sum.map σ₀ (Sum.map σ₁ id) i) j =
      planeMap π (fanCorner Γ₀ Γ₁ P i j) := by
    rintro (e | e | u) j <;> fin_cases j <;>
      simp [fanCorner, hσ₀, hσ₁, hQ]
  have hcentre : ∀ i, fanCentre Δ₀ Δ₁ Q (Sum.map σ₀ (Sum.map σ₁ id) i) =
      planeMap π (fanCentre Γ₀ Γ₁ P i) := by
    rintro (e | e | u)
    · have hm := h₀.middle e
      rw [PlaneWeb.segmentMiddle] at hm
      simp only [fanCentre, Sum.map_inl, planeMap_apply, hσ₀, add_comm (Γ₀.head e),
        add_comm (π (Γ₀.head e)), hm]
    · have hm := h₁.middle e
      rw [PlaneWeb.segmentMiddle] at hm
      simp only [fanCentre, Sum.map_inr, Sum.map_inl, planeMap_apply, hσ₁, hm]
    · simp [fanCentre, hC]
  have hv : ∀ t k, V' (tri t) k = planeMap π (V t k) := by
    intro t k
    obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
    rw [htri, membraneTriangleEquiv_fan, hV'def, hVdef, membraneVertex_membraneFan,
      membraneVertex_membraneFan, hcorner, hcorner, hcentre]
    fin_cases k <;> rfl
  have hlab : ∀ t, membraneLabel Δ₀ Δ₁ (tri t) = membraneLabel Γ₀ Γ₁ t := by
    intro t
    obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
    rw [htri, membraneTriangleEquiv_fan, membraneLabel_membraneFan, membraneLabel_membraneFan]
    rcases i with e | e | u <;> simp [fanLabel, hσ₀, hσ₁]
  let σ : Fin (membraneSize Γ₀ Γ₁) × Fin 3 ≃ Fin (membraneSize Δ₀ Δ₁) × Fin 3 :=
    Equiv.prodCongr tri (Equiv.refl _)
  have hside : ∀ s, sidesAlong V' (σ s) = (sidesAlong V s).map σ.toEmbedding :=
    sidesAlong_map_equiv tri hv
  have htail : ∀ s, tail V' (σ s) = planeMap π (tail V s) := fun s => hv _ _
  have hhead : ∀ s, head V' (σ s) = planeMap π (head V s) := fun s => hv _ _
  have hapex : ∀ s : Fin (membraneSize Γ₀ Γ₁) × Fin 3,
      V' (σ s).1 ((σ s).2 + 2) = planeMap π (V s.1 (s.2 + 2)) := fun s => hv _ _
  -- at a binding the renamed sides are right-handed
  have hthree : ∀ a b c, RightHandThree V (membraneLabel Γ₀ Γ₁) a b c →
      RightHandThree V' (membraneLabel Δ₀ Δ₁) (σ a) (σ b) (σ c) := by
    intro a b c habc
    obtain ⟨e₁, e₂, -, hthick, -, -⟩ := rightHandNext_spec (membraneVertex_injective h) habc
    refine ⟨by rw [hside, habc.sides]; simp, σ.injective.ne habc.ne_ab,
      σ.injective.ne habc.ne_bc, σ.injective.ne habc.ne_ac, by rw [htail, hhead, habc.tail_b],
      by rw [hhead, htail, habc.head_b], by rw [htail, hhead, habc.tail_c],
      by rw [hhead, htail, habc.head_c],
      (hlab a.1).trans (habc.flow.trans (by rw [← hlab b.1, ← hlab c.1]; rfl)), ?_⟩
    rw [htail, hhead, hapex, hapex, hapex]
    rcases membraneFan_edge_cases h a with ⟨a', ha', hne, -, -⟩ | ⟨i, j, rfl, -⟩
    · have hc := congrArg Finset.card ha'
      rw [habc.sides, Finset.card_pair hne,
        Finset.card_eq_three.2 ⟨a, b, c, habc.ne_ab, habc.ne_ac, habc.ne_bc, rfl⟩] at hc
      omega
    have hvert : ∀ p : ℝ × ℝ, ((p, (0 : ℝ)) ∈ edge V (rimSide Γ₀ Γ₁ i j) ∨
        (p, (1 : ℝ)) ∈ edge V (rimSide Γ₀ Γ₁ i j)) →
        RightHandOrder
          (planeMap π (tail V (rimSide Γ₀ Γ₁ i j)) - planeMap π (head V (rimSide Γ₀ Γ₁ i j)))
          (planeMap π (V (rimSide Γ₀ Γ₁ i j).1 ((rimSide Γ₀ Γ₁ i j).2 + 2)) -
            planeMap π (head V (rimSide Γ₀ Γ₁ i j)))
          (planeMap π (V b.1 (b.2 + 2)) - planeMap π (head V (rimSide Γ₀ Γ₁ i j)))
          (planeMap π (V c.1 (c.2 + 2)) - planeMap π (head V (rimSide Γ₀ Γ₁ i j))) := by
      intro p hp
      have ho := habc.order
      rw [← e₂, ← e₁] at ho ⊢
      rcases hp with hp | hp
      · obtain ⟨ε, ⟨hε, -⟩, fan, hfan, hcover⟩ :=
          membrane_lower_collar (Γ := Γ₀) (Γ' := Γ₁) (P := P)
        exact SlabFoam.rightHandOrder_rename (F := membraneFoam h) h₀ fan Γ₀.head Γ₀.tail
          (fun _ => Or.inr ⟨rfl, rfl⟩) (show (0 : ℝ) ≠ ε from hε.ne) (fun e j => (hfan e j).2)
          hcover hthick hp ho
      · obtain ⟨ε, ⟨hε, -⟩, fan, hfan, hcover⟩ :=
          membrane_upper_collar (Γ := Γ₀) (Γ' := Γ₁) (P := P)
        exact SlabFoam.rightHandOrder_rename (F := membraneFoam h) h₁ fan Γ₁.tail Γ₁.head
          (fun _ => Or.inl ⟨rfl, rfl⟩) (show (1 : ℝ) ≠ 1 - ε by linarith)
          (fun e j => (hfan e j).2) hcover hthick hp ho
    have hedge : edge V (rimSide Γ₀ Γ₁ i j) =
        s(fanCorner Γ₀ Γ₁ P i j, fanCorner Γ₀ Γ₁ P i (j + 1)) := by
      rw [edge, hVdef, (ends_rimSide P i j).1, (ends_rimSide P i j).2.1]
    rcases i with e | e | u
    · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      · exact hvert (Γ₀.tail e) (Or.inl (by rw [hedge]; simp [fanCorner]))
      · exact hvert (Γ₀.tail e) (Or.inl (by rw [hedge]; simp [fanCorner]))
      · exact rightHandOrder_rename_middle h h' h₀ h₁ hQ hC hturn (p := Γ₀.tail e)
          (q := Γ₀.head e) ⟨Sum.inl e, rfl, rfl⟩ (by simp [fanCorner]) habc
      · exact hvert (Γ₀.head e) (Or.inl (by rw [hedge]; simp [fanCorner]))
    · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      · exact hvert (Γ₁.tail e) (Or.inr (by rw [hedge]; simp [fanCorner]))
      · exact hvert (Γ₁.head e) (Or.inr (by rw [hedge]; simp [fanCorner]))
      · exact rightHandOrder_rename_middle h h' h₀ h₁ hQ hC hturn (p := Γ₁.tail e)
          (q := Γ₁.head e) ⟨Sum.inr e, rfl, rfl⟩ (by simp [fanCorner]) habc
      · exact hvert (Γ₁.tail e) (Or.inr (by rw [hedge]; simp [fanCorner]))
    · obtain ⟨x, hx⟩ := h.exists_segment j
      exact rightHandOrder_rename_middle h h' h₀ h₁ hQ hC hturn ⟨x, rfl, rfl⟩
        (by simpa [fanCorner] using hx.symm) habc
  have hnext : ∀ s, rightHandNext V' (σ s) = σ (rightHandNext V s) := by
    intro s
    have hrest : ¬ IsBinding V s → rightHandNext V' (σ s) = σ (rightHandNext V s) := fun hb => by
      rw [rightHandNext_of_not_binding hb, rightHandNext_of_not_binding]
      rwa [IsBinding, hside, Finset.card_map]
    rcases edgeShape_membrane h s with ⟨hc, -⟩ | ⟨s', hs', hne, -, -⟩ | ⟨a, b, c, habc, hs⟩
    · exact hrest (by rw [IsBinding, hc]; omega)
    · exact hrest (by rw [IsBinding, hs', Finset.card_pair hne]; omega)
    · obtain ⟨e₁, e₂, e₃, -⟩ := rightHandNext_spec (membraneVertex_injective h) habc
      obtain ⟨f₁, f₂, f₃, -⟩ := rightHandNext_spec (membraneVertex_injective h') (hthree a b c habc)
      rcases hs with rfl | rfl | rfl
      · rw [f₁, e₁]
      · rw [f₂, e₂]
      · rw [f₃, e₃]
  let e : (FoamBetween.membrane h).toFoam.Relabelling (FoamBetween.membrane h').toFoam :=
    { tri := tri, point := planeMap π, shift := fun _ => 0
      injOn := (planeMap π).injective.injOn
      vertex_eq := fun t k => by
        rw [add_zero]
        exact hv t k
      next_eq := fun s => by
        simp only [add_zero]
        exact hnext s
      thickness_eq := hlab }
  refine ⟨e, rfl, fun N c => e.numerator_colouringEquiv (fun f => ?_) c⟩
  show (1 : MvPolynomial (Fin _) ℤ) = MvPolynomial.rename _ 1
  rw [map_one]

end GlFoam
