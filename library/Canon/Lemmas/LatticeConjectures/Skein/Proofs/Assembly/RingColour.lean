/-
An invariant sees the colour of a ring only up to isomorphism.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Relation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.RingBox
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Cutting
import Canon.Lemmas.LatticeConjectures.Skein.Spanning.LaneExpr

/-!
# An invariant sees the colour of a ring only up to isomorphism

Let `e` be an isomorphism of the objects of two signed colours. The ring that carries the first
signed colour on one half and the second on the other, with coupons `e` and `e⁻¹` between them,
lies in two boxes: in one the coupons compose to the identity of the first colour, in the other
to the identity of the second. So an invariant gives rings of the two colours the same value.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.map_ring_congr`: the statement.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB RibbonSkein
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {a b : C × Bool}

/-- An isomorphism of signed colours and its inverse as two coupons on one ribbon. -/
def isoExpr (e : signedObj a ≅ signedObj b) :
    RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a) :=
  ((RibbonDiagramB.coupon (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b) e.hom).comp
      (RibbonDiagramB.id (FreeMonoidalCategory.of b))).comp
    ((RibbonDiagramB.id (FreeMonoidalCategory.of b)).comp
      (RibbonDiagramB.coupon (FreeMonoidalCategory.of b) (FreeMonoidalCategory.of a) e.inv))

/-- The value of the two coupons is the identity. -/
theorem eval_isoExpr [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (e : signedObj a ≅ signedObj b) :
    eval θ (isoExpr e) = eval θ (RibbonDiagramB.id (FreeMonoidalCategory.of a)) := by
  simp only [isoExpr, eval_comp, eval_id]
  change (e.hom ≫ 𝟙 (signedObj b)) ≫ 𝟙 (signedObj b) ≫ e.inv = 𝟙 (signedObj a)
  simp

/-- The drawing of the two coupons: the first colour near the faces, the second between. -/
theorem figure_isoExpr_fst (e : signedObj a ≅ signedObj b) :
    (isoExpr e).figure.1 =
      {z | z ∈ (boundary (FreeMonoidalCategory.of a)).column ∧
          z.1.2.2 ∈ Icc (0 : ℝ) (1 / 12)} ∪
        {z | z ∈ (boundary (FreeMonoidalCategory.of a)).column ∧
          z.1.2.2 ∈ Icc (11 / 12 : ℝ) 1} ∪
        {z | z ∈ (boundary (FreeMonoidalCategory.of b)).column ∧
          z.1.2.2 ∈ Icc (1 / 6 : ℝ) (5 / 6)} := by
  ext z
  simp only [isoExpr, RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union,
    Figure.mem_map_squeeze_iff, mem_empty_iff_false, or_false, Boundary.mem_cylinder_iff,
    mem_legs_single_iff, Boundary.relevel_mem_column _ two_pos, relevel_height, level,
    Bool.false_eq_true, if_false, if_true, sub_zero, mem_Icc, mem_ofPred_eq]
  constructor
  · rintro (((⟨h, h0, h1⟩ | ⟨h, h0, h1⟩) | ⟨⟨h0, h1⟩, h⟩) |
      (⟨⟨h0, h1⟩, h⟩ | ⟨h, h0, h1⟩ | ⟨h, h0, h1⟩))
    · exact Or.inl (Or.inl ⟨h, by linarith, by linarith⟩)
    · exact Or.inr ⟨h, by linarith, by linarith⟩
    · exact Or.inr ⟨h, by linarith, by linarith⟩
    · exact Or.inr ⟨h, by linarith, by linarith⟩
    · exact Or.inr ⟨h, by linarith, by linarith⟩
    · exact Or.inl (Or.inr ⟨h, by linarith, by linarith⟩)
  · rintro ((⟨h, h0, h1⟩ | ⟨h, h0, h1⟩) | ⟨h, h0, h1⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨h, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, by linarith, by linarith⟩))
    · rcases le_total z.1.2.2 (1 / 4) with h2 | h2
      · exact Or.inl (Or.inl (Or.inr ⟨h, by linarith, by linarith⟩))
      rcases le_total z.1.2.2 (1 / 2) with h3 | h3
      · exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, h⟩)
      rcases le_total z.1.2.2 (3 / 4) with h4 | h4
      · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, by linarith, by linarith⟩))

/-- The squares of the two coupons. -/
theorem figure_isoExpr_snd (e : signedObj a ≅ signedObj b) :
    (isoExpr e).figure.2 =
      {(squeeze false ∘ squeeze false ∘ unitSquare.domRestrict square, Arrow.mk e.hom),
        (squeeze true ∘ squeeze true ∘ unitSquare.domRestrict square, Arrow.mk e.inv)} := by
  have h : ∀ (a b : C × Bool) (f : signedObj a ⟶ signedObj b),
      Arrow.mk ((rowIso (FreeMonoidalCategory.of a)).hom ≫ f ≫
        (rowIso (FreeMonoidalCategory.of b)).inv) = Arrow.mk f := fun a b f =>
    congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id f))
  simp [isoExpr, RibbonDiagramB.figure, Figure.map, iSup_legFigure_snd, Boundary.cylinder,
    Set.pair_comm]
  erw [h, h]

/-- The ring that carries `a` on one half and `b` on the other, with coupons `e` and `e⁻¹`
between, turned by `φ`. -/
def isoRingFigure (φ : ℝ) (e : signedObj a ≅ signedObj b) : Figure C :=
  (ringPoints a (Icc (φ + 25 / 36) (φ + 41 / 36)) ∪
      ringPoints b (Icc (φ + 7 / 36) (φ + 23 / 36)),
    {(fun q => arcBox φ (squeeze false (squeeze false (square q.1))), Arrow.mk e.hom),
      (fun q => arcBox φ (squeeze true (squeeze true (square q.1))), Arrow.mk e.inv)})

/-- Turned by a half turn, the ring is the one of the inverse isomorphism. -/
theorem isoRingFigure_symm (e : signedObj a ≅ signedObj b) :
    isoRingFigure (1 / 2) e.symm = isoRingFigure 0 e := by
  have hb : ringPoints b (Icc (1 / 2 + 25 / 36) (1 / 2 + 41 / 36)) =
      ringPoints b (Icc (0 + 7 / 36) (0 + 23 / 36)) :=
    Subset.antisymm
      (ringPoints_subset b fun s hs => ⟨-1, by
        push_cast; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
      (ringPoints_subset b fun s hs => ⟨1, by
        push_cast; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
  have ha : Icc (1 / 2 + 7 / 36 : ℝ) (1 / 2 + 23 / 36) = Icc (0 + 25 / 36) (0 + 41 / 36) := by
    norm_num
  have hbox : ∀ φ φ' : ℝ, ∀ p p' : ℝ × ℝ × ℝ, p.1 = p'.1 → p.2.1 = p'.2.1 →
      ∀ n : ℤ, boxParam φ p.2.2 = boxParam φ' p'.2.2 + n → arcBox φ p = arcBox φ' p' :=
    fun φ φ' p p' h1 h2 n h3 => by simp only [arcBox, h1, h2, h3, ringStrand_add_int]
  refine Prod.ext ?_ ?_
  · simp only [isoRingFigure, hb, ha]
    exact union_comm _ _
  · simp only [isoRingFigure, Iso.symm_hom, Iso.symm_inv]
    have h₀ : (fun q : unitSquare => arcBox (1 / 2) (squeeze false (squeeze false (square q.1)))) =
        fun q => arcBox 0 (squeeze true (squeeze true (square q.1))) := funext fun q =>
      hbox _ _ _ _ rfl rfl 0 (by simp [boxParam, squeeze, square, level]; ring)
    have h₁ : (fun q : unitSquare => arcBox (1 / 2) (squeeze true (squeeze true (square q.1)))) =
        fun q => arcBox 0 (squeeze false (squeeze false (square q.1))) := funext fun q =>
      hbox _ _ _ _ rfl rfl 1 (by simp [boxParam, squeeze, square, level]; ring)
    rw [h₀, h₁]
    exact Set.pair_comm _ _

/-- The ring runs straight through the box turned by `φ`. -/
theorem isStraightThrough_arcBox (a : C × Bool) (φ : ℝ) :
    IsStraightThrough (arcBox φ) (boundary (FreeMonoidalCategory.of a)) (1 / 8)
      (shapeFigure (slabRing a.1 a.2 2 0)) where
  square w hw := by
    rw [shapeFigure_slabRing] at hw
    exact hw.elim
  line := by
    have hcol : {z | z ∈ (boundary (FreeMonoidalCategory.of a)).column ∧
        z.1 ∈ collaredCube (1 / 8)} = {z | z ∈ (boundary (FreeMonoidalCategory.of a)).column ∧
        z.1.2.2 ∈ Icc (-(1 / 8) : ℝ) (1 + 1 / 8)} := by
      ext z
      refine and_congr_right fun hz => ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
      all_goals
        obtain ⟨p, hp, -, -, -, -, h1, h2, -⟩ := hz
        obtain rfl : p = ((1 / 2, 1 / 2), (1, 0), a.1, a.2) := hp
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    rw [shapeFigure_slabRing, hcol, image_column_arcBox]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, -, x, hx, y, hy, c, rfl⟩, p, ⟨-, -, h0, h1⟩, hp⟩
      obtain ⟨-, -, n, hn⟩ := ringStrand_inj
        (by linarith [Real.neg_pi_div_two_lt_arctan (p.2.1 - 1 / 2), Real.pi_lt_four]) two_pos
        (hp : arcBox φ p = ringStrand 2 0 s)
      simp only [boxParam] at hn
      exact ⟨s + n, ⟨by simp only [boxParam]; linarith, by simp only [boxParam]; linarith⟩,
        x, hx, y, hy, c, by rw [ringStrand_add_int, deriv_ringStrand_add_int]⟩
    · intro z hz
      refine ⟨ringPoints_subset a (fun s _ => ⟨-⌊s⌋, ?_⟩) hz, ?_⟩
      · push_cast
        exact ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
      · obtain ⟨s, hs, x, -, y, -, c, rfl⟩ := hz
        simp only [boxParam] at hs
        refine ⟨(1 / 2, 1 / 2, 3 / 2 * (s - φ - 1 / 12)),
          ⟨by norm_num, by norm_num, by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        rw [(arcBox_centre φ _).1]
        exact congrArg _ (by simp only [boxParam]; ring)

/-- The box turned by `φ` does not meet itself with its collar. -/
theorem injOn_arcBox_collared (φ : ℝ) : InjOn (arcBox φ) (collaredCube (1 / 8)) := by
  rintro ⟨x, y, t⟩ hp ⟨x', y', t'⟩ hp' h
  obtain ⟨-, -, ht0, ht1⟩ := hp
  obtain ⟨-, -, ht0', ht1'⟩ := hp'
  exact arcBox_eq_imp (by linarith) (by linarith) h

/-- The ring outside the box turned by `φ`. -/
theorem exists_ringOuter (a : C × Bool) (φ : ℝ) :
    ∃ S₀ : Shape C,
      IsOuter (fun _ : Unit => arcBox φ) (fun _ => boundary (FreeMonoidalCategory.of a))
        (fun _ => boundary (FreeMonoidalCategory.of a)) S₀ ∧
      shapeFigure S₀ =
        (ringPoints a (Icc φ (φ + 1 / 12) ∪ Icc (φ + 3 / 4) (φ + 1)), ∅) := by
  obtain ⟨S₀, h₁, h₂⟩ := exists_cut (σ := fun _ : Unit => arcBox φ)
    (A := fun _ => boundary (FreeMonoidalCategory.of a)) (isBoxes_arcBox φ)
    (by norm_num : (0 : ℝ) < 1 / 8) (fun _ => injOn_arcBox_collared φ)
    (fun j j' h => absurd (Subsingleton.elim j j') h)
    (isLoose_framedRing a.1 a.2 two_pos 0 0) (fun _ => isStraightThrough_arcBox a φ)
  refine ⟨S₀, h₁, ?_⟩
  rw [h₂, shapeFigure_slabRing]
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨⟨s, -, x, hx, y, hy, c, rfl⟩, hout⟩
    refine ⟨s + (-⌊s - φ⌋ : ℤ), ?_, x, hx, y, hy, c,
      by rw [ringStrand_add_int, deriv_ringStrand_add_int]⟩
    push_cast
    have h1 := Int.floor_le (s - φ)
    have h2 := Int.lt_floor_add_one (s - φ)
    rcases le_or_gt (s - ⌊s - φ⌋) (φ + 1 / 12) with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    rcases le_or_gt (φ + 3 / 4) (s - ⌊s - φ⌋) with h' | h'
    · exact Or.inr ⟨by linarith, by linarith⟩
    refine absurd ?_ (hout ())
    refine ⟨(1 / 2, 1 / 2, 3 / 2 * (s - ⌊s - φ⌋ - φ - 1 / 12)),
      ⟨by norm_num, by norm_num, by linarith, by linarith⟩, ?_⟩
    change arcBox φ _ = ringStrand 2 0 s
    rw [(arcBox_centre φ _).1, ← ringStrand_add_int 2 0 s (-⌊s - φ⌋)]
    refine congrArg _ ?_
    simp only [boxParam]
    push_cast
    ring
  · rintro hz
    refine ⟨ringPoints_subset a (fun s _ => ⟨-⌊s⌋, ?_⟩) hz, ?_⟩
    · push_cast
      exact ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
    · obtain ⟨s, hs, x, -, y, -, c, rfl⟩ := hz
      rintro - ⟨p, ⟨-, -, h0, h1⟩, hp⟩
      obtain ⟨-, -, n, hn⟩ := ringStrand_inj
        (by linarith [Real.neg_pi_div_two_lt_arctan (p.2.1 - 1 / 2), Real.pi_lt_four]) two_pos
        (hp : arcBox φ p = ringStrand 2 0 s)
      simp only [boxParam] at hn
      have hn0 : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
        rcases hs with h | h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
      obtain rfl : n = 0 := by
        have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast hn0.1, by exact_mod_cast hn0.2⟩
        omega
      push_cast at hn
      rcases hs with h | h <;> linarith [h.1, h.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
  {k : Type*} [CommRing k] [BraidedCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {Z : Type*} [AddCommGroup Z]
  [Module k Z] {f : InManifold C o → Z} {U : Set M}

/-- The ring with two coupons has the value of the ring of the colour outside their box. -/
theorem IsRegionInvariant.exists_isoRing (hf : IsRegionInvariant k θ U f)
    (hθ : TensorCat.IsRibbon θ) (hψ : IsSpaceChart o ψ N)
    (hshell : ∀ q, planarNorm q ∈ Ioo (3 / 2) (5 / 2) → q.2.2 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) →
      q ∈ N ∧ ψ q ∈ U)
    (φ : ℝ) (e : signedObj a ≅ signedObj b) {T : InManifold C o}
    (hT : T.figure = Figure.image I ψ (shapeFigure (slabRing a.1 a.2 2 0))) :
    ∃ P : InManifold C o, P.figure = Figure.image I ψ (isoRingFigure φ e) ∧ f P = f T := by
  obtain ⟨S₀, hS, hfig⟩ := exists_ringOuter a φ
  have hσ := isBoxes_arcBox φ
  have hσN : ∀ _ : Unit, range (arcBox φ) ⊆ N := fun _ => range_subset_iff.2 fun p =>
    (hshell _ (arcBox_mem_shell φ p).1 (arcBox_mem_shell φ p).2).1
  have hσU : ∀ _ : Unit, (ψ ∘ arcBox φ) '' Icc 0 1 ⊆ U := fun _ => by
    rintro _ ⟨p, -, rfl⟩
    exact (hshell _ (arcBox_mem_shell φ p).1 (arcBox_mem_shell φ p).2).2
  have hSN : ∀ q ∈ shapePoints S₀, q ∈ N ∧ ψ q ∈ U := fun q hq => by
    rw [shapePoints_eq_figure, hfig] at hq
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty] at hq
    obtain ⟨_, ⟨s, -, x, -, y, -, c, rfl⟩, rfl⟩ := hq
    refine hshell _ ?_ (by simp [ringStrand])
    rw [planarNorm_ringStrand zero_le_two]
    norm_num
  obtain ⟨Φ, hΦ⟩ := hf.exists_multilinearMap (hψ := hψ) (hσ := hσ) (hσN := hσN) (hS := hS)
    (hN := fun q hq => (hSN q hq).1) hθ (image_subset_iff.2 fun q hq => (hSN q hq).2) hσU
  refine ⟨boxGraph hψ hσ hσN hS (fun q hq => (hSN q hq).1) fun _ => isoExpr e, ?_, ?_⟩
  · refine (figure_boxGraph _).trans ?_
    rw [iSup_const, hfig]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_sup, sup_eq_union, Figure.map, figure_isoExpr_fst, image_union,
        image_column_arcBox, isoRingFigure]
      refine Subset.antisymm (union_subset (ringPoints_union a _ _ ▸ union_subset ?_ ?_)
        (union_subset (union_subset ?_ ?_) ?_)) (union_subset ?_ ?_)
      · refine subset_union_of_subset_left (ringPoints_subset a fun s hs => ⟨1, ?_⟩) _
        push_cast
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · refine subset_union_of_subset_left (ringPoints_subset a fun s hs => ⟨0, ?_⟩) _
        push_cast
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · refine subset_union_of_subset_left (ringPoints_subset a fun s hs => ⟨1, ?_⟩) _
        simp only [boxParam, mem_Icc] at hs ⊢
        push_cast
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · refine subset_union_of_subset_left (ringPoints_subset a fun s hs => ⟨0, ?_⟩) _
        simp only [boxParam, mem_Icc] at hs ⊢
        push_cast
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · refine subset_union_of_subset_right (ringPoints_subset b fun s hs => ⟨0, ?_⟩) _
        simp only [boxParam, mem_Icc] at hs ⊢
        push_cast
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [← ringPoints_union, ← union_assoc, ← ringPoints_union]
        refine subset_union_of_subset_left (ringPoints_subset a fun s hs => ?_) _
        simp only [boxParam, mem_Icc, mem_union] at hs ⊢
        obtain ⟨h1, h2⟩ := hs
        rcases le_total s (φ + 3 / 4) with h | h
        · exact ⟨0, Or.inr (Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
        rcases le_total s (φ + 1) with h' | h'
        · exact ⟨0, Or.inl (Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
        rcases le_total s (φ + 13 / 12) with h'' | h''
        · exact ⟨-1, Or.inl (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
        · exact ⟨-1, Or.inr (Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩)⟩
      · refine subset_union_of_subset_right (subset_union_of_subset_right
          (ringPoints_subset b fun s hs => ⟨0, ?_⟩) _) _
        simp only [boxParam, mem_Icc] at hs ⊢
        push_cast
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · simp only [Prod.snd_sup, sup_eq_union, empty_union, Figure.map, figure_isoExpr_snd,
        image_pair, isoRingFigure]
      rfl
  · have hD : (boxGraph hψ hσ hσN hS (fun q hq => (hSN q hq).1)
        fun _ => RibbonDiagramB.id (FreeMonoidalCategory.of a)).figure = T.figure := by
      refine (figure_boxGraph _).trans ?_
      rw [iSup_const, hfig, hT, shapeFigure_slabRing]
      refine congrArg _ (Prod.ext ?_ (by simp [RibbonDiagramB.figure, Boundary.cylinder,
        Figure.map]))
      have hcyl : (RibbonDiagramB.id (FreeMonoidalCategory.of a) : RibbonDiagramB C _ _).figure.1 =
          {z | z ∈ (boundary (FreeMonoidalCategory.of a)).column ∧
            z.1.2.2 ∈ Icc (0 : ℝ) 1} := by
        ext z
        simp only [RibbonDiagramB.figure, Boundary.mem_cylinder_iff, mem_ofPred_eq]
        exact and_comm
      simp only [Prod.fst_sup, sup_eq_union, Figure.map, hcyl, image_column_arcBox,
        ← ringPoints_union]
      refine Subset.antisymm (ringPoints_subset a fun s hs => ?_)
        (ringPoints_subset a fun s hs => ?_)
      · refine ⟨-⌊s⌋, ?_⟩
        push_cast
        exact ⟨by linarith [Int.floor_le s], by linarith [Int.lt_floor_add_one s]⟩
      · refine ⟨-⌊s - φ⌋, ?_⟩
        simp only [boxParam, mem_union, mem_Icc]
        push_cast
        have h1 := Int.floor_le (s - φ)
        have h2 := Int.lt_floor_add_one (s - φ)
        rcases le_total (s - φ - ⌊s - φ⌋) (1 / 12) with h | h
        · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
        rcases le_total (s - φ - ⌊s - φ⌋) (3 / 4) with h' | h'
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    rw [hΦ, ← InManifold.ext_figure hD, hΦ]
    exact congrArg Φ (funext fun _ => eval_isoExpr θ e)

/-- **An invariant sees the colour of a ring only up to isomorphism**: rings of the radius `2`
whose signed colours have isomorphic objects have one value. -/
theorem IsRegionInvariant.map_ring_congr (hf : IsRegionInvariant k θ U f)
    (hθ : TensorCat.IsRibbon θ) (hψ : IsSpaceChart o ψ N)
    (hshell : ∀ q, planarNorm q ∈ Ioo (3 / 2) (5 / 2) → q.2.2 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) →
      q ∈ N ∧ ψ q ∈ U)
    (e : signedObj a ≅ signedObj b) {T T' : InManifold C o}
    (hT : T.figure = Figure.image I ψ (shapeFigure (slabRing a.1 a.2 2 0)))
    (hT' : T'.figure = Figure.image I ψ (shapeFigure (slabRing b.1 b.2 2 0))) : f T = f T' := by
  obtain ⟨P, hP, hPT⟩ := hf.exists_isoRing hθ hψ hshell 0 e hT
  obtain ⟨P', hP', hPT'⟩ := hf.exists_isoRing hθ hψ hshell (1 / 2) e.symm hT'
  rw [← hPT, ← hPT', InManifold.ext_figure (hP.trans ?_)]
  rw [hP', isoRingFigure_symm]

end LatticeConjectures.Skein
