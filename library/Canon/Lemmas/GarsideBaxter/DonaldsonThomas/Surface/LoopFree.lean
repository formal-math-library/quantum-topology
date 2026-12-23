/-
An ideal triangulation without loops at a given puncture, reached by diagonal exchanges.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Corners
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.Surface.TypeCompact

/-!
# Loop-free triangulations at a puncture

Let `p` be one of at least two marked points of a compact connected surface and suppose that it is
not on the boundary.  If some side has both ends at `p` in a triangulation without self-folded
faces, then some face has exactly two corners at `p`: otherwise the faces with three corners at `p`
would be closed under gluing, hence all faces.  The exchange at the side between two such corners
replaces it by a diagonal with an end elsewhere.  It creates no self-folded face, since two glued
neighbouring sides of the square would make the corner at their common end a whole ideal vertex,
and the two ends of the old diagonal are one ideal vertex.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_isProperExchange_of_loop`: one step, with fewer loops at
  the puncture.
* `GarsideBaxter.DonaldsonThomas.exists_loopFree`: proper exchanges reach a triangulation with at
  most one corner of every face at the puncture.
-/

open Filter Topology Set Surface
open scoped Manifold

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [TopologicalSpace K] {P : Finset K} {F E : Type*}
  {T : IdealTriangulation ↥((P : Set K)ᶜ) F E}

section Connected

variable [CompactSpace K] [T2Space K]

/-- A face becomes closed on adding the points to which its corners tend. -/
theorem isClosed_range_faceMap_union (T : IdealTriangulation ↥((P : Set K)ᶜ) F E) (f : F) :
    IsClosed (range (fun x => (T.faceMap f x : K)) ∪ {p | ∃ k, CornerTendsto T f k p}) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  simp only [mem_compl_iff, mem_union, mem_range, mem_ofPred_eq, not_or, not_exists] at hy
  choose q _ hq using fun k => exists_cornerTendsto T f k
  have hne : ∀ k, q k ≠ y := fun k h => hy.2 k (h ▸ hq k)
  choose U V hU hV hqU hyV hUV using fun k => t2_separation (hne k)
  have hev : ∀ k, ∃ ε > 0, ∀ x : idealTriangle, 1 - ε < (x : Fin 3 → ℝ) k →
      (T.faceMap f x : K) ∈ U k := fun k => by
    have h := hq k
    rw [CornerTendsto, comap_single_eq] at h
    exact ((hasBasis_comap_apply_idealTriangle k).tendsto_left_iff.1 h) _
      ((hU k).mem_nhds (hqU k))
  choose ε hε hεU using hev
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, ∀ i, δ ≤ ε i :=
    ⟨min (min (ε 0) (ε 1)) (ε 2), lt_min (lt_min (hε _) (hε _)) (hε _), fun i => by
      fin_cases i <;> simp⟩
  set A := (fun x => (T.faceMap f x : K)) '' {x | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - δ}
  have hA : IsClosed A := ((IdealRealization.isCompact_truncated hδ).image
    (continuous_subtype_val.comp (T.continuous_faceMap f))).isClosed
  refine mem_of_superset (inter_mem ((iInter_mem (f := 𝓝 y)).2 fun k => (hV k).mem_nhds (hyV k))
    (hA.isOpen_compl.mem_nhds (x := y) ?_)) ?_
  · rintro ⟨x, -, hx⟩
    exact hy.1 x hx
  · rintro z ⟨hzV, hzA⟩ (⟨x, rfl⟩ | ⟨k, hk⟩)
    · by_cases h : ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - δ
      · exact hzA ⟨x, h, rfl⟩
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact disjoint_left.1 (hUV i) (hεU i x (by linarith [hδε i])) (mem_iInter.1 hzV i)
    · exact disjoint_left.1 (hUV k) ((hq k).unique hk ▸ hqU k) (mem_iInter.1 hzV k)

variable [ConnectedSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]

/-- A non-empty set of faces that contains the neighbours of its faces contains all faces. -/
theorem mem_of_forall_side_eq (T : IdealTriangulation ↥((P : Set K)ᶜ) F E) {A : Set F}
    (hA : ∀ f g k l, T.side f k = T.side g l → f ∈ A → g ∈ A) (hne : A.Nonempty) (g : F) :
    g ∈ A := by
  have := T.finite_faces
  let C : Set F → Set K := fun B =>
    ⋃ f ∈ B, (range (fun x => (T.faceMap f x : K)) ∪ {p | ∃ k, CornerTendsto T f k p})
  have hC : ∀ B, IsClosed (C B) := fun B =>
    (toFinite B).isClosed_biUnion fun f _ => isClosed_range_faceMap_union T f
  have hinv : ∀ q q' : F × Fin 3, CornerGlued T.side q q' → (q.1 ∈ A) = (q'.1 ∈ A) := fun q q' h =>
    propext ⟨hA _ _ _ _ h.2, hA _ _ _ _ h.2.symm⟩
  have hdisj : ∀ z, z ∈ C A → z ∈ C Aᶜ → False := by
    intro z hzA hzB
    obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 hzA
    obtain ⟨f', hf', hzf'⟩ := mem_iUnion₂.1 hzB
    rcases hzf with ⟨x, rfl⟩ | ⟨k, hk⟩
    · rcases hzf' with ⟨x', hx'⟩ | ⟨k', hk'⟩
      · rcases T.faceMap_eq_faceMap_iff.1 (Subtype.ext hx') with ⟨rfl, -⟩ | ⟨k, l, -, h, -⟩
        · exact hf' hf
        · exact hf' (hA _ _ _ _ h.symm hf)
      · exact (T.faceMap f x).2 (Finset.mem_coe.2 hk'.mem)
    · rcases hzf' with ⟨x', rfl⟩ | ⟨k', hk'⟩
      · exact (T.faceMap f' x').2 (Finset.mem_coe.2 hk.mem)
      · exact hf' ((congrArg (Quot.lift (fun q : F × Fin 3 => q.1 ∈ A) hinv)
          (vertex_eq_of_cornerTendsto hk hk')).mp hf)
  have hcov : ∀ z, z ∈ C A ∨ z ∈ C Aᶜ := by
    intro z
    obtain ⟨f, hf⟩ : ∃ f, z ∈ range (fun x => (T.faceMap f x : K)) ∪
        {p | ∃ k, CornerTendsto T f k p} := by
      by_cases hz : z ∈ P
      · obtain ⟨f, k, h⟩ := exists_cornerTendsto_eq T hz
        exact ⟨f, Or.inr ⟨k, h⟩⟩
      · obtain ⟨f, x, h⟩ := T.exists_faceMap_eq ⟨z, hz⟩
        exact ⟨f, Or.inl ⟨x, congrArg Subtype.val h⟩⟩
    by_cases h : f ∈ A
    · exact Or.inl (mem_biUnion h hf)
    · exact Or.inr (mem_biUnion (Set.mem_compl h) hf)
  have hclopen : IsClopen (C A) := ⟨hC A, by
    convert (hC Aᶜ).isOpen_compl using 1
    exact Set.ext fun z => ⟨hdisj z, (hcov z).resolve_right⟩⟩
  obtain ⟨f₀, hf₀⟩ := hne
  have huniv : C A = univ := hclopen.eq_univ
    ⟨_, mem_biUnion hf₀ (Or.inl ⟨IdealRealization.centre, rfl⟩)⟩
  by_contra hg
  exact hdisj (T.faceMap g (IdealRealization.centre)) (huniv ▸ mem_univ _)
    (mem_biUnion (Set.mem_compl hg) (Or.inl ⟨IdealRealization.centre, rfl⟩))

end Connected

/-! ### One exchange -/

/-- In the square of a loop, the two outer sides at an end of the loop are not glued: their corners
would be a whole ideal vertex, without the corner at the other end of the loop. -/
theorem side_add_two_ne_side_add_one [CompactSpace K] [T2Space K]
    [ChartedSpace (EuclideanHalfSpace 2) K] {f₁ f₂ : F} {k₁ k₂ : Fin 3} {p : K} (hf : f₁ ≠ f₂)
    (hd : T.side f₁ k₁ = T.side f₂ k₂) (h₀ : CornerTendsto T f₁ k₁ p)
    (h₁ : CornerTendsto T f₁ (k₁ + 1) p) : T.side f₁ (k₁ + 2) ≠ T.side f₂ (k₂ + 1) := by
  intro hc
  have he : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have he' : ∀ a b : Fin 3, a + 2 = b → a = b + 1 := by decide
  have hne : ∀ a b : Fin 3, ((f₁, a) : F × Fin 3) ≠ (f₂, b) := fun a b h =>
    hf (congrArg Prod.fst h)
  -- the only partner of a side is its mate
  have hmate : ∀ {u v w : F × Fin 3}, u ≠ v → T.side u.1 u.2 = T.side v.1 v.2 →
      u ≠ w → T.side u.1 u.2 = T.side w.1 w.2 → w = v := fun {u v w} huv suv huw suw => by
    rcases T.side_le_two _ _ _ suv (suv.symm.trans suw) with h | h | h
    · exact absurd h huv
    · exact h.symm
    · exact absurd h huw
  let s : F × Fin 3 → Prop := fun q => q = (f₁, k₁) ∨ q = (f₂, k₂ + 1)
  have hs : ∀ q q', CornerGlued T.side q q' → s q = s q' := by
    rintro ⟨f, k⟩ ⟨g, l⟩ ⟨huv, suv⟩
    refine propext ⟨?_, ?_⟩
    · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · obtain ⟨rfl, hl⟩ := Prod.mk.inj (hmate (hne _ _) hd huv suv)
        exact Or.inr (congrArg _ (he' _ _ hl))
      · obtain ⟨rfl, hl⟩ := Prod.mk.inj (hmate (hne _ _).symm hc.symm huv suv)
        exact Or.inl (congrArg _ (add_right_cancel hl))
    · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact Or.inr (hmate (hne _ _) hc huv.symm suv.symm)
      · simp only [he] at huv suv
        exact Or.inl (hmate (hne _ _).symm hd.symm huv.symm suv.symm)
  have h := congrArg (Quot.lift s hs) (vertex_eq_of_cornerTendsto h₀ h₁)
  rcases h.mp (Or.inl rfl) with h' | h'
  · exact fin_three_add_one_ne k₁ (congrArg Prod.snd h')
  · exact hne _ _ h'

variable [DecidableEq F]

/-- After a diagonal exchange the start of a side off the diagonal stays where it was. -/
theorem cornerTendsto_diagonalExchange [CompactSpace K] [T2Space K] {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {f : F} {k : Fin 3}
    (h₁ : (f, k) ≠ (f₁, k₁)) (h₂ : (f, k) ≠ (f₂, k₂)) {q : K} :
    (CornerTendsto (T.diagonalExchange hf hd) f k q ↔
      CornerTendsto T (DiagonalExchange.perm f₁ k₁ f₂ k₂ (f, k)).1
        (DiagonalExchange.perm f₁ k₁ f₂ k₂ (f, k)).2 q) ∧
    (CornerTendsto (T.diagonalExchange hf hd) f (k + 1) q ↔
      CornerTendsto T (DiagonalExchange.perm f₁ k₁ f₂ k₂ (f, k)).1
        ((DiagonalExchange.perm f₁ k₁ f₂ k₂ (f, k)).2 + 1) q) := by
  -- two sequences on the side, going into its two ends
  have ht := IdealRealization.one_div_add_one_div_two_mem
  have hlim : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1) / 2) atTop (𝓝 1) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2).const_sub 1
  let a : ℕ → idealTriangle := fun n =>
    ⟨sideAt k (1 / ((n : ℝ) + 1) / 2), sideAt_mem k (ht n).1 (ht n).2⟩
  let b : ℕ → idealTriangle := fun n =>
    ⟨sideAt k (1 - 1 / ((n : ℝ) + 1) / 2),
      sideAt_mem k (by linarith [(ht n).2]) (by linarith [(ht n).1])⟩
  choose a' ha' a0 a1 a2 using fun n => DiagonalExchange.face_of_side (side := T.side) hf h₁ h₂
    (x := a n) (sideAt_add_two k _)
  choose b' hb' b0 b1 b2 using fun n => DiagonalExchange.face_of_side (side := T.side) hf h₁ h₂
    (x := b n) (sideAt_add_two k _)
  constructor
  · obtain ⟨r, -, hr⟩ := exists_cornerTendsto (T.diagonalExchange hf hd) f k
    obtain ⟨r', -, hr'⟩ := exists_cornerTendsto T (DiagonalExchange.perm f₁ k₁ f₂ k₂ (f, k)).1
      (DiagonalExchange.perm f₁ k₁ f₂ k₂ (f, k)).2
    have hx : ∀ n, (a n : Fin 3 → ℝ) k = 1 - 1 / ((n : ℝ) + 1) / 2 := fun n => sideAt_self k _
    obtain rfl : r = r' := tendsto_nhds_unique
      (hr.tendsto (a := a) (hlim.congr fun n => (hx n).symm))
      ((hr'.tendsto (a := a') (hlim.congr fun n => ((a0 n).trans (hx n)).symm)).congr fun n => by
        rw [T.diagonalExchange_faceMap hf hd, ha']
        rfl)
    exact ⟨fun h => hr.unique h ▸ hr', fun h => hr'.unique h ▸ hr⟩
  · obtain ⟨r, -, hr⟩ := exists_cornerTendsto (T.diagonalExchange hf hd) f (k + 1)
    obtain ⟨r', -, hr'⟩ := exists_cornerTendsto T (DiagonalExchange.perm f₁ k₁ f₂ k₂ (f, k)).1
      ((DiagonalExchange.perm f₁ k₁ f₂ k₂ (f, k)).2 + 1)
    have hx : ∀ n, (b n : Fin 3 → ℝ) (k + 1) = 1 - 1 / ((n : ℝ) + 1) / 2 :=
      fun n => sideAt_add_one k _
    obtain rfl : r = r' := tendsto_nhds_unique
      (hr.tendsto (a := b) (hlim.congr fun n => (hx n).symm))
      ((hr'.tendsto (a := b') (hlim.congr fun n => ((b1 n).trans (hx n)).symm)).congr fun n => by
        rw [T.diagonalExchange_faceMap hf hd, hb']
        rfl)
    exact ⟨fun h => hr.unique h ▸ hr', fun h => hr'.unique h ▸ hr⟩

variable [CompactSpace K] [T2Space K] [ChartedSpace (EuclideanHalfSpace 2) K]

/-- **One step.**  An exchange at a loop at `p` whose face has a corner elsewhere is proper and
lowers the number of loops at `p`. -/
theorem exists_isProperExchange_of_loop (hT : ∀ f, Function.Injective (T.side f)) {p : K}
    (hpi : p ∉ TopManifold.boundary 2 K) {f₁ : F} {k₁ : Fin 3} (h₀ : CornerTendsto T f₁ k₁ p)
    (h₁ : CornerTendsto T f₁ (k₁ + 1) p) (h₂ : ¬ CornerTendsto T f₁ (k₁ + 2) p) :
    ∃ T', IsProperExchange T T' ∧
      {c : F × Fin 3 | CornerTendsto T' c.1 c.2 p ∧ CornerTendsto T' c.1 (c.2 + 1) p}.ncard <
        {c : F × Fin 3 | CornerTendsto T c.1 c.2 p ∧ CornerTendsto T c.1 (c.2 + 1) p}.ncard := by
  have := T.finite_faces
  obtain ⟨f₂, k₂, hd, hne⟩ : ∃ g l, T.side f₁ k₁ = T.side g l ∧ (g, l) ≠ (f₁, k₁) := by
    by_contra! hcon
    exact hpi (mem_boundary_of_cornerTendsto h₀ fun g l h => hcon g l h.symm)
  have hf : f₁ ≠ f₂ := by
    rintro rfl
    exact hne (by rw [hT f₁ hd])
  have hinj := hT f₁
  have hinj₂ := hT f₂
  have e11 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  have e21 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have h₁' : CornerTendsto T f₂ k₂ p :=
    (cornerTendsto_of_side_eq hne hd.symm).2 h₁
  have h₀' : CornerTendsto T f₂ (k₂ + 1) p :=
    (cornerTendsto_of_side_eq hne.symm hd).1 h₀
  have hbc := side_add_two_ne_side_add_one hf hd h₀ h₁
  have hda := side_add_two_ne_side_add_one hf.symm hd.symm h₁' h₀'
  set T' := T.diagonalExchange hf hd
  have hside : ∀ f, Function.Injective (T'.side f) := by
    intro f
    have hfs : T'.side f = flipSide T.side f₁ k₁ f₂ k₂ f := rfl
    rw [hfs]
    rcases eq_or_ne f f₁ with rfl | hf1
    · refine injective_of_forall_ne_add_one fun j => ?_
      rcases fin_three_cases k₁ j with rfl | rfl | rfl
      · rw [flipSide_fst _ _ _ _ _ hf, flipSide_fst_add_one _ _ _ _ _ hf]
        exact hinj.ne (fin_three_add_two_ne _).symm
      · rw [e11, flipSide_fst_add_one _ _ _ _ _ hf, flipSide_fst_add_two _ _ _ _ _ hf]
        exact hbc
      · rw [e21, flipSide_fst _ _ _ _ _ hf, flipSide_fst_add_two _ _ _ _ _ hf, hd]
        exact hinj₂.ne (fin_three_add_one_ne k₂)
    rcases eq_or_ne f f₂ with rfl | hf2
    · refine injective_of_forall_ne_add_one fun j => ?_
      rcases fin_three_cases k₂ j with rfl | rfl | rfl
      · rw [flipSide_snd _ _ _ _ _ hf, flipSide_snd_add_one _ _ _ _ _ hf]
        exact hinj₂.ne (fin_three_add_two_ne _).symm
      · rw [e11, flipSide_snd_add_one _ _ _ _ _ hf, flipSide_snd_add_two _ _ _ _ _ hf]
        exact hda
      · rw [e21, flipSide_snd _ _ _ _ _ hf, flipSide_snd_add_two _ _ _ _ _ hf, ← hd]
        exact hinj.ne (fin_three_add_one_ne k₁)
    have : flipSide T.side f₁ k₁ f₂ k₂ f = T.side f :=
      funext fun k => flipSide_of_ne _ _ _ _ _ hf1 hf2 k
    rw [this]
    exact hT f
  refine ⟨T', ⟨f₁, f₂, k₁, k₂, hf, hd, rfl, hside⟩, ?_⟩
  have hff : ∀ a b : Fin 3, ((f₁, a) : F × Fin 3) ≠ (f₂, b) := fun a b h =>
    hf (congrArg Prod.fst h)
  have hoff : ∀ c ∈ {c : F × Fin 3 | CornerTendsto T' c.1 c.2 p ∧ CornerTendsto T' c.1 (c.2 + 1) p},
      c ≠ (f₁, k₁) ∧ c ≠ (f₂, k₂) := by
    rintro c ⟨hc₀, hc₁⟩
    constructor <;> rintro rfl
    · have h := (cornerTendsto_diagonalExchange (T := T) hf hd (f := f₁) (k := k₁ + 1)
        (fun h => fin_three_add_one_ne k₁ (congrArg Prod.snd h)) (hff _ _) (q := p)).1.1 hc₁
      rw [DiagonalExchange.perm_fst_add_one k₁ k₂ hf] at h
      exact h₂ h
    · have hc : CornerTendsto T' f₂ (k₂ + 2 + 1) p := by rw [e21]; exact hc₀
      have h := (cornerTendsto_diagonalExchange (T := T) hf hd (f := f₂) (k := k₂ + 2)
        (hff _ _).symm (fun h => fin_three_add_two_ne k₂ (congrArg Prod.snd h)) (q := p)).2.1 hc
      rw [DiagonalExchange.perm_snd_add_two k₁ k₂] at h
      change CornerTendsto T f₁ (k₁ + 1 + 1) p at h
      rw [e11] at h
      exact h₂ h
  rw [← ncard_image_of_injective _ (DiagonalExchange.perm f₁ k₁ f₂ k₂).injective]
  refine ncard_lt_ncard ⟨?_, fun hsub => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨hc1, hc2⟩ := hoff c hc
    have h := cornerTendsto_diagonalExchange (T := T) hf hd (f := c.1) (k := c.2) hc1 hc2 (q := p)
    exact ⟨h.1.1 hc.1, h.2.1 hc.2⟩
  · obtain ⟨c, hc, hc'⟩ := hsub (show (f₁, k₁) ∈ _ from ⟨h₀, h₁⟩)
    have hfix : DiagonalExchange.perm f₁ k₁ f₂ k₂ (f₁, k₁) = (f₁, k₁) :=
      DiagonalExchange.perm_of_ne k₁ k₂
        (fun h => fin_three_add_one_ne k₁ (congrArg Prod.snd h).symm)
        (fun h => fin_three_add_two_ne k₁ (congrArg Prod.snd h).symm) (hff _ _) (hff _ _)
    exact (hoff c hc).1 ((DiagonalExchange.perm f₁ k₁ f₂ k₂).injective (hc'.trans hfix.symm))

/-- Proper exchanges reach a triangulation with at most one corner of every face at a given
interior marked point, on a connected surface with another marked point. -/
theorem exists_loopFree_of_connected [ConnectedSpace K] {p : K}
    (hpi : p ∉ TopManifold.boundary 2 K) (hP : 2 ≤ P.card)
    (T : IdealTriangulation ↥((P : Set K)ᶜ) F E) (hT : ∀ f, Function.Injective (T.side f)) :
    ∃ T', Relation.ReflTransGen IsProperExchange T T' ∧
      (∀ f, Function.Injective (T'.side f)) ∧
      ∀ f k l, CornerTendsto T' f k p → CornerTendsto T' f l p → k = l := by
  induction hn : {c : F × Fin 3 | CornerTendsto T c.1 c.2 p ∧
    CornerTendsto T c.1 (c.2 + 1) p}.ncard using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    subst hn
    by_cases hnone : ∀ f k, CornerTendsto T f k p → ¬ CornerTendsto T f (k + 1) p
    · refine ⟨T, .refl, hT, fun f k l hk hl => ?_⟩
      rcases fin_three_cases k l with rfl | rfl | rfl
      · rfl
      · exact absurd hl (hnone f k hk)
      · have hcyc : ∀ j : Fin 3, j + 2 + 1 = j := by decide
        exact absurd ((hcyc k).symm ▸ hk) (hnone f (k + 2) hl)
    push Not at hnone
    obtain ⟨f₀, k₀, hk₀, hk₀'⟩ := hnone
    obtain ⟨f, k, h₀, h₁, h₂⟩ : ∃ f k, CornerTendsto T f k p ∧ CornerTendsto T f (k + 1) p ∧
        ¬ CornerTendsto T f (k + 2) p := by
      by_contra! hcon
      -- the faces with all three corners at `p` are closed under gluing
      have hall : ∀ f k, CornerTendsto T f k p → CornerTendsto T f (k + 1) p →
          ∀ i, CornerTendsto T f i p := fun f k a b i => by
        rcases fin_three_cases k i with rfl | rfl | rfl
        · exact a
        · exact b
        · exact hcon f k a b
      have hA : ∀ f g k l, T.side f k = T.side g l → f ∈ {f | ∀ i, CornerTendsto T f i p} →
          g ∈ {f | ∀ i, CornerTendsto T f i p} := by
        intro f g k l h hfA
        rcases eq_or_ne (f, k) (g, l) with he | hne
        · obtain ⟨rfl, -⟩ := Prod.mk.inj he
          exact hfA
        · exact hall g l ((cornerTendsto_of_side_eq hne.symm h.symm).2 (hfA (k + 1)))
            ((cornerTendsto_of_side_eq hne h).1 (hfA k))
      obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (show 1 < P.card by omega) p
      obtain ⟨g, i, hg⟩ := exists_cornerTendsto_eq T hq
      exact hqp (hg.unique (mem_of_forall_side_eq T hA ⟨f₀, hall f₀ k₀ hk₀ hk₀'⟩ g i))
    obtain ⟨T₁, hstep, hlt⟩ := exists_isProperExchange_of_loop hT hpi h₀ h₁ h₂
    obtain ⟨-, -, -, -, -, -, -, hT₁⟩ := id hstep
    obtain ⟨T', hch, hT', hfree⟩ := ih _ hlt T₁ hT₁ rfl
    exact ⟨T', .head hstep hch, hT', hfree⟩

omit [CompactSpace K] [T2Space K] [ChartedSpace (EuclideanHalfSpace 2) K]

/-- **A triangulation without loops at a puncture.**  From every triangulation without
self-folded faces of a surface with at least two marked points, proper exchanges lead to one in
which no face has two corners at a given marked point off the boundary. -/
theorem exists_loopFree {g b : ℕ} (hK : IsOfType K g b 0) {p : K}
    (hpi : p ∉ TopManifold.boundary 2 K) (hP : 2 ≤ P.card)
    (T : IdealTriangulation ↥((P : Set K)ᶜ) F E) (hT : ∀ f, Function.Injective (T.side f)) :
    ∃ T', Relation.ReflTransGen IsProperExchange T T' ∧
      (∀ f, Function.Injective (T'.side f)) ∧
      ∀ f k l, CornerTendsto T' f k p → CornerTendsto T' f l p → k = l := by
  have := hK.compactSpace
  have := hK.t2Space
  have := hK.connectedSpace
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isOfType hK
  exact exists_loopFree_of_connected hpi hP T hT

end GarsideBaxter.DonaldsonThomas
