/-
Lemmas only: a tiled surface bounds the Alexander gradings of grid homology of a knot.
-/
import Canon.Grid.Link
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.EulerCharacteristicKnot
import Canon.Lemmas.Grid.HalfTurnGrading
import Canon.Lemmas.Grid.SignedTensorV
import Canon.Lemmas.Grid.TileSurface.Acyclic
import Canon.Lemmas.KnotFloer.HatInvariance

/-!
# The genus bound from a tiled surface

Let a grid diagram of grid number `n` of a knot carry a tiled surface of `R` tiles.  The Alexander
grading of a state is a constant plus the signed number of its points in the tiles, so the states
beyond the extreme values have two points in some tile and carry no tilde homology.  Applied to
the diagram and to its half turn this gives that the hat homology vanishes in every Alexander
grading `s` with `2 s > R - n + 1` (`Grid.Diagram.IsTiling.two_mul_le_of_nontrivial`).
-/

open scoped Manifold

namespace Grid

variable {n : ℕ}

/-- The reflection of a tile in the diagonal. -/
def RectB.flipTile (T : RectB n) : RectB n :=
  ⟨T.bottom, T.top, T.left, T.right, T.bottom_ne_top, T.left_ne_right⟩

/-- A reflected tile holds as many points of the reflected state. -/
theorem card_tileColumns_flipTile (T : RectB n) (y : Equiv.Perm (Fin n)) :
    (tileColumns T.flipTile y).card = (tileColumns T y⁻¹).card := by
  refine Finset.card_equiv y fun i => ?_
  rw [mem_tileColumns, mem_tileColumns]
  simp [RectB.flipTile, and_comm]

/-- The corners of a reflected tile are the reflected corners. -/
theorem cornerChain_flipTile (T : RectB n) (i j : Fin n) :
    cornerChain T.flipTile (i, j) = cornerChain T (j, i) := by
  simp only [cornerChain, cornerSum, RectB.flipTile, Prod.mk.injEq, and_comm]
  ring

/-- A factor of a product with one element has one element, if every factor is nonempty. -/
theorem subsingleton_factor {κ : Type*} {β : κ → Type*} [∀ i, Nonempty (β i)]
    (h : Subsingleton (∀ i, β i)) (i : κ) : Subsingleton (β i) := by
  classical
  refine ⟨fun a b => ?_⟩
  have := congrFun (h.elim (Function.update (fun j => Classical.arbitrary (β j)) i a)
    (Function.update (fun j => Classical.arbitrary (β j)) i b)) i
  simpa using this

namespace Diagram

variable {G : Diagram n} {ι : Type*} [Fintype ι] {T : ι → RectB n} {σ : ι → ℤˣ}

/-- The reflected tiles, with opposite signs, form a tiled surface of the turned diagram. -/
theorem IsTiling.halfTurn (hT : G.IsTiling T σ) :
    G.halfTurn.IsTiling (fun t => (T t).flipTile) (fun t => -σ t) where
  block_X t i h := hT.block_O t (G.O.symm i) (by
    rw [Equiv.apply_symm_apply]
    exact ⟨h.2, h.1⟩)
  block_O t i h := hT.block_X t (G.X.symm i) (by
    rw [Equiv.apply_symm_apply]
    exact ⟨h.2, h.1⟩)
  block_corner t t' p hp h := hT.block_corner t t' (p.2, p.1) (by
    obtain ⟨i, j⟩ := p
    simp only [IsTileCorner, RectB.flipTile, Prod.mk.injEq] at hp ⊢
    tauto) ⟨h.2, h.1⟩
  corners p := by
    obtain ⟨i, j⟩ := p
    have h := hT.corners (j, i)
    simp only [cornerChain_flipTile, Units.val_neg, neg_mul, Finset.sum_neg_distrib]
    rw [h, neg_sub]
    have e1 : (G.halfTurn.X i = j) = (G.O j = i) :=
      propext ⟨fun e => by rw [← e]; exact G.O.apply_symm_apply i,
        fun e => by rw [← e]; exact G.O.symm_apply_apply j⟩
    have e2 : (G.halfTurn.O i = j) = (G.X j = i) :=
      propext ⟨fun e => by rw [← e]; exact G.X.apply_symm_apply i,
        fun e => by rw [← e]; exact G.X.symm_apply_apply j⟩
    simp only [e1, e2]

/-- On a diagram of a knot the total Alexander grading of a state is a constant plus the signed
number of its points in the tiles. -/
theorem IsTiling.exists_totalAlexander_eq (hG : ∀ i j, G.comp i = G.comp j)
    (hT : G.IsTiling T σ) :
    ∃ c : ℤ, ∀ x, G.totalAlexander x = c + ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card := by
  refine ⟨G.totalAlexander 1 - ∑ t, (σ t : ℤ) * (tileColumns (T t) 1).card, fun x => ?_⟩
  have hrect : ∀ r : EmptyRectB n,
      G.totalAlexander r.src - ∑ t, (σ t : ℤ) * (tileColumns (T t) r.src).card =
        G.totalAlexander r.tgt - ∑ t, (σ t : ℤ) * (tileColumns (T t) r.tgt).card := by
    intro r
    rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨i₀⟩⟩
    · exact isEmptyElim r.rect.left
    have h := G.alexander_src_sub_tgt r (G.comp i₀)
    rw [G.alexander_eq_totalAlexander hG, G.alexander_eq_totalAlexander hG] at h
    have hcols : G.columns (G.comp i₀) = Finset.univ :=
      Finset.eq_univ_of_forall fun i => G.mem_columns.2 (hG i i₀)
    rw [hcols, ← Int.cast_sub, Int.cast_inj] at h
    have hsum : ∑ i, (r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)) =
        ∑ t, (σ t : ℤ) * cornerSum (T t) r.rect.chain := by
      simp only [cornerSum_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, hT.corners, Fintype.sum_prod_type, sub_mul,
        ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    rw [hsum] at h
    have hd : ∑ t, (σ t : ℤ) * cornerSum (T t) r.rect.chain =
        ∑ t, (σ t : ℤ) * (tileColumns (T t) r.src).card -
          ∑ t, (σ t : ℤ) * (tileColumns (T t) r.tgt).card := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← r.tileCount_src_sub_tgt (T t)]
      ring
    rw [hd] at h
    linarith
  have := eq_of_forall_emptyRect
    (fun y => G.totalAlexander y - ∑ t, (σ t : ℤ) * (tileColumns (T t) y).card) hrect x 1
  linarith

/-- A state with at most one point in every tile has signed number of points at most the number
of positive tiles and at least minus the number of negative ones. -/
theorem sum_mem_Icc_of_not_isCrowded {x : Equiv.Perm (Fin n)} (h : ¬ IsCrowded T x) :
    -((Finset.univ.filter fun t => σ t = -1).card : ℤ) ≤
        ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card ∧
      ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card ≤
        ((Finset.univ.filter fun t => σ t = 1).card : ℤ) := by
  have h1 : ∀ t, ((tileColumns (T t) x).card : ℤ) ≤ 1 := fun t => by
    have : ¬ 2 ≤ (tileColumns (T t) x).card := fun e => h ⟨t, e⟩
    omega
  have h0 : ∀ t, 0 ≤ ((tileColumns (T t) x).card : ℤ) := fun t => by omega
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_neg_distrib]
  constructor
  · refine Finset.sum_le_sum fun t _ => ?_
    rcases Int.units_eq_one_or (σ t) with e | e <;> simp [e, h0 t, h1 t]
  · refine Finset.sum_le_sum fun t _ => ?_
    rcases Int.units_eq_one_or (σ t) with e | e <;> simp [e, h0 t, h1 t]

/-- A tiled surface of a diagram with a column has a tile. -/
theorem IsTiling.nonempty (hT : G.IsTiling T σ) (i : Fin n) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hT.corners (i, G.X i)
  rw [Finset.univ_eq_empty, Finset.sum_empty, if_pos rfl, if_neg (G.O_ne_X i)] at this
  omega

/-- If every state of an Alexander grading of a knot diagram has two points in some tile, the
hat homology vanishes in that grading. -/
theorem IsTiling.subsingleton_gridHomology_singleton (hG : ∀ i j, G.comp i = G.comp j)
    (hT : G.IsTiling T σ) (k : Type*) [CommRing k] {S : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) (i : Fin n) (s : ℤ)
    (hcr : ∀ x, G.totalAlexander x = s → IsCrowded T x) (d : ℤ) :
    Subsingleton (G.gridHomology k S {i} d fun _ => (s : ℚ)) := by
  classical
  have := hT.nonempty i
  have := G.subsingleton_component_of_forall_comp_eq hG
  have htilde := hT.subsingleton_gridHomology hG k hS d (fun _ => (s : ℚ)) fun x hx => by
    refine hcr x ?_
    have h := congrFun hx (G.comp i)
    rw [G.alexander_eq_totalAlexander hG] at h
    exact_mod_cast h
  obtain ⟨e⟩ := G.nonempty_gridHomology_univ_equiv_pi_subsets_of_isSignFunction k hS (fun _ => i)
    (fun c => Subsingleton.elim _ _) d fun _ => (s : ℚ)
  have himg : Finset.univ.image (fun _ : G.Component => i) = {i} := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨G.comp i, h.symm⟩⟩
  rw [himg] at e
  have hpi : Subsingleton (∀ T' : {T' : Finset (Fin n) // T' ⊆ ({i} : Finset (Fin n))ᶜ},
      G.gridHomology k S {i} (d + T'.1.card)
        ((fun _ => (s : ℚ)) + ∑ j ∈ T'.1, Pi.single (G.comp j) 1)) :=
    e.symm.toEquiv.subsingleton
  have h0 : (G.gridHomology k S {i} (d + (∅ : Finset (Fin n)).card)
      ((fun _ => (s : ℚ)) + ∑ j ∈ (∅ : Finset (Fin n)), Pi.single (G.comp j) 1)) =
      G.gridHomology k S {i} d fun _ => (s : ℚ) := by simp
  rw [← h0]
  exact subsingleton_factor hpi ⟨∅, Finset.empty_subset _⟩

/-- **The genus bound from a tiled surface.**  If a grid diagram `G` of grid number `n` of a knot
carries a tiled surface of `R` tiles, the hat grid homology of every grid diagram of the knot
vanishes in each Alexander grading `s` with `2 s > R - n + 1`. -/
theorem IsTiling.two_mul_le_of_nontrivial {m : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : G.Presents K) (hT : G.IsTiling T σ) (G' : Diagram m) (hK' : G'.Presents K)
    (S : SignAssignment m) (u : {u : G'.Component → Fin m // ∀ c, G'.comp (u c) = c}) (d : ℚ)
    (s : ℤ) (hs : Nontrivial (KnotFloer.hatHomology G' S u d s)) :
    2 * s ≤ (Fintype.card ι : ℤ) - n + 1 := by
  classical
  obtain ⟨start, hstart⟩ := presents_iff_exists_presentsAt.mp hK
  have hsub : ∀ {H : Diagram n}, H.Presents K → ∀ i j, H.comp i = H.comp j := fun {H} h i j => by
    have : Subsingleton H.Component := Fintype.card_le_one_iff_subsingleton.1 h.card_eq.le
    exact Subsingleton.elim _ _
  have hH : G.halfTurn.Presents K :=
    presents_iff_exists_presentsAt.mpr ⟨_, hstart.halfTurn⟩
  have hG := hsub hK
  have hG' := hsub hH
  obtain ⟨c, hc⟩ := hT.exists_totalAlexander_eq hG
  obtain ⟨S₀⟩ := nonempty_signAssignment n
  have key : ∀ (H : Diagram n) (T' : ι → RectB n) (σ' : ι → ℤˣ), H.Presents K →
      H.IsTiling T' σ' → ∃ x, H.totalAlexander x = s ∧ ¬ IsCrowded T' x := by
    intro H T' σ' hHK hT'
    by_contra hcon
    push Not at hcon
    have hH1 := hsub hHK
    have := H.subsingleton_component_of_forall_comp_eq hH1
    obtain ⟨uH⟩ : Nonempty {u : H.Component → Fin n // ∀ c, H.comp (u c) = c} :=
      ⟨⟨fun c => (H.comp_surjective c).choose, fun c => (H.comp_surjective c).choose_spec⟩⟩
    obtain ⟨e⟩ := KnotFloer.nonempty_hatHomology_addEquiv_of_presents K G' H hK' hHK S S₀ u uH d s
    have hz : Subsingleton (KnotFloer.hatHomology H S₀ uH d s) := by
      unfold KnotFloer.hatHomology
      suffices h : ∀ p : {p : ℤ × (H.Component → ℚ) //
          (p.1 : ℚ) + ((Fintype.card H.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (s : ℚ)},
          Subsingleton (KnotFloer.hatLinkHomology H S₀ uH p.1.1 p.1.2) from
        ⟨fun a b => DFinsupp.ext fun p => (h p).elim (a p) (b p)⟩
      intro p
      obtain ⟨⟨e', b⟩, -, hb⟩ := p
      have hb' : b = fun _ => (s : ℚ) := funext fun c' => by
        rw [Fintype.sum_subsingleton _ c'] at hb
        exact hb
      subst hb'
      have himg : Finset.univ.image uH.1 =
          {uH.1 (Classical.choice (Fintype.card_pos_iff.1 (hHK.card_eq.symm ▸ Nat.one_pos)))} := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨c', h⟩ => by rw [← h]; exact congrArg _ (Subsingleton.elim _ _),
          fun h => ⟨_, h.symm⟩⟩
      unfold KnotFloer.hatLinkHomology
      rw [himg]
      exact hT'.subsingleton_gridHomology_singleton hH1 ℤ (S₀.isSignFunction ℤ) _ s
        (fun x hx => hcon x hx) e'
    have := e.toEquiv.subsingleton
    exact not_subsingleton (KnotFloer.hatHomology G' S u d s) this
  obtain ⟨x, hx, hxc⟩ := key G T σ hK hT
  obtain ⟨y, hy, hyc⟩ := key G.halfTurn _ _ hH hT.halfTurn
  have hyc' : ¬ IsCrowded T y⁻¹ := fun ⟨t, ht⟩ =>
    hyc ⟨t, by rw [card_tileColumns_flipTile]; exact ht⟩
  have hy' : G.totalAlexander y⁻¹ = -s - ((n : ℤ) - 1) := by
    obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨start 0⟩
    have h := G.halfTurn_alexander_inv y⁻¹ i₀
    rw [inv_inv, G.halfTurn.alexander_eq_totalAlexander hG', hy,
      G.alexander_eq_totalAlexander hG] at h
    have hnum : G.numO (G.comp i₀) = n := by
      unfold numO
      rw [Finset.eq_univ_of_forall fun i => G.mem_columns.2 (hG i i₀), Finset.card_fin]
    rw [hnum] at h
    have h' : ((G.totalAlexander y⁻¹ : ℤ) : ℚ) = ((-s - ((n : ℤ) - 1) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h'
  have h1 := (sum_mem_Icc_of_not_isCrowded (σ := σ) hxc).2
  have h2 := (sum_mem_Icc_of_not_isCrowded (σ := σ) hyc').1
  have hcard : ((Finset.univ.filter fun t => σ t = 1).card : ℤ) +
      (Finset.univ.filter fun t => σ t = -1).card = Fintype.card ι := by
    rw [← Nat.cast_add, Nat.cast_inj, ← Finset.card_union_of_disjoint, ← Finset.card_univ]
    · congr 1
      ext t
      simpa using Int.units_eq_one_or (σ t)
    · refine Finset.disjoint_filter.2 fun t _ e1 e2 => ?_
      rw [e1] at e2
      exact absurd e2 (by decide)
  rw [hc] at hx hy'
  omega

end Diagram

end Grid
