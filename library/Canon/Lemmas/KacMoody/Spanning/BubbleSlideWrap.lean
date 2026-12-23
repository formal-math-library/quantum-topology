/-
The bubble slide through one strand: bubbles of the colour of the strand, and strands `F`.
-/
import Canon.Lemmas.KacMoody.Spanning.ClosedBub
import Canon.Lemmas.KacMoody.Spanning.BubbleSlideSame

/-!
# The bubble slide through one strand: the colour of the strand, and the strands `F`

The statement `KacMoody.Spanning.BubbleSlide` asks that a bubble of colour `i` on the left of
a letter `l` be, on the entries at its word, a polynomial in the dot on `l` and the bubbles of
colour `i` on the right of `l`. This file proves it from the slides through the strands `E_j`
with `j ≠ i`.

* `KacMoody.Spanning.exists_adjoin_cwBub`, `KacMoody.Spanning.exists_adjoin_ccwBub`: a bubble
  of a given degree, real or fake, is a polynomial in the bubbles with dots of its region.
* `KacMoody.Spanning.bubbleSlide_E_same`, `KacMoody.Spanning.bubbleSlide_E_same_right`: the
  slides of a bubble of colour `i` through a strand `E_i`, from the left to the right and from
  the right to the left.
* `KacMoody.Spanning.bubbleSlide_F_of_E`: the slide from the left to the right through a strand
  `F_j` follows from the slide from the right to the left through a strand `E_j`, because
  `F_j` is the composite `(η_j F_j) ; (F_j ε_j)`: the bubble passes under the cup, through its
  leg `E_j`, and over the cap.
* `KacMoody.Spanning.bubbleSlide_F_same`: the slide of a bubble of colour `i` through a strand
  `F_i`.
* `KacMoody.Spanning.bubbleSlide_of_ne`: `KacMoody.Spanning.BubbleSlide` from the slides in both
  directions through the strands `E_j` of another colour.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {c : X → I → kˣ} {Q : I → I → MvPolynomial (Fin 2) k}

/-- The dot on a letter `E_i`. -/
theorem ZdotL_E (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    (ZdotL a ur (1, i) v : Module.End k (UFam k α R a)) = Zdot a ur i v :=
  if_pos rfl

/-- The dot on a letter `F_i`. -/
theorem ZdotL_F (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I)) :
    (ZdotL a ur (-1, i) v : Module.End k (UFam k α R a)) = ZdotF a ur i v :=
  if_neg (show ¬((-1 : ℤˣ) = 1) by decide)

/-- A bubble in a region is a member of a family of projected operators of spans of diagrams
from the empty word to itself, all of whose members are bubbles of the same colour. -/
theorem exists_isSpanOp_of_mem_bubAt {a : X} {ur : List (Letter I)} {i : I}
    {v : List (Letter I)} {B : Module.End k (UFam k α R a)} (hB : B ∈ bubAt k α R a ur i v) :
    ∃ T : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a),
      IsSpanOp a T [] [] ∧ B = T ur v ∧ ∀ ur' v', T ur' v' ∈ bubAt k α R a ur' i v' := by
  obtain ⟨m, rfl | rfl⟩ := hB
  · exact ⟨fun ur v => ZbubCW a ur i m v, isSpanOp_bubCW a i m, rfl,
      fun ur' v' => ⟨m, Or.inl rfl⟩⟩
  · exact ⟨fun ur v => ZbubCCW a ur i m v, isSpanOp_bubCCW a i m, rfl,
      fun ur' v' => ⟨m, Or.inr rfl⟩⟩

/-- A polynomial in operators that commute with the projection onto the entries at a word
commutes with it. -/
theorem P_apply_of_mem_adjoin (a : X) (ur w : List (Letter I))
    {S : Set (Module.End k (UFam k α R a))}
    (hS : ∀ s ∈ S, ∀ g : UFam k α R a, P a ur w (s g) = s (P a ur w g))
    {D : Module.End k (UFam k α R a)} (hD : D ∈ Algebra.adjoin k S) (f : UFam k α R a) :
    P a ur w (D f) = D (P a ur w f) := by
  have hc : Commute (P a ur w) D :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute hD fun s hs =>
      LinearMap.ext fun g => hS s hs g
  exact LinearMap.congr_fun hc.eq f

/-- A bubble commutes with the projection onto the entries at its word. -/
theorem P_apply_of_mem_bubAt {a : X} {ur : List (Letter I)} {i : I} {v : List (Letter I)}
    {B : Module.End k (UFam k α R a)} (hB : B ∈ bubAt k α R a ur i v) (g : UFam k α R a) :
    P a ur v (B g) = B (P a ur v g) := by
  obtain ⟨T, hT, rfl, -⟩ := exists_isSpanOp_of_mem_bubAt hB
  exact (hT.proj ur v g).trans (hT.sees ur v g).symm

/-- A clockwise bubble of a given degree, real or fake, is on the entries at its word a
polynomial in the bubbles with dots of its region. -/
theorem exists_adjoin_cwBub (h : I → X →+ ℤ) (c : X → I → kˣ) (a : X) (ur : List (Letter I))
    (i : I) (n : ℕ) (v : List (Letter I)) :
    ∃ D ∈ Algebra.adjoin k (bubAt k α R a ur i v), ∀ f : UFam k α R a,
      ZcwBub h c a ur i n v f = D (P a ur v f) := by
  by_cases hn : 0 ≤ h i (wordAct (act α) v a) - 1 + n
  · refine ⟨_, Algebra.subset_adjoin ⟨(h i (wordAct (act α) v a) - 1 + n).toNat, Or.inl rfl⟩,
      fun f => ?_⟩
    rw [ZcwBub_of_nonneg a ur i n v hn]
    exact ((isSpanOp_bubCW a i _).sees ur v f).symm
  · have hD := invSeries_mem (Algebra.adjoin k (bubAt k α R a ur i v))
      (c (wordAct (act α) v a) i : k)
      (q := fun b => ZbubCCW a ur i (-h i (wordAct (act α) v a) - 1 + b).toNat v)
      (fun b => Algebra.subset_adjoin ⟨_, Or.inr rfl⟩) (n + 1) n
    refine ⟨_, hD, fun f => ?_⟩
    rw [ZcwBub_of_neg a ur i n v (not_le.1 hn), Module.End.mul_apply]
    exact P_apply_of_mem_adjoin a ur v (fun s hs g => P_apply_of_mem_bubAt hs g) hD f

/-- A counterclockwise bubble of a given degree, real or fake, is on the entries at its word a
polynomial in the bubbles with dots of its region. -/
theorem exists_adjoin_ccwBub (h : I → X →+ ℤ) (c : X → I → kˣ) (a : X) (ur : List (Letter I))
    (i : I) (n : ℕ) (v : List (Letter I)) :
    ∃ D ∈ Algebra.adjoin k (bubAt k α R a ur i v), ∀ f : UFam k α R a,
      ZccwBub h c a ur i n v f = D (P a ur v f) := by
  by_cases hn : 0 ≤ -h i (wordAct (act α) v a) - 1 + n
  · refine ⟨_, Algebra.subset_adjoin ⟨(-h i (wordAct (act α) v a) - 1 + n).toNat, Or.inr rfl⟩,
      fun f => ?_⟩
    rw [ZccwBub_of_nonneg a ur i n v hn]
    exact ((isSpanOp_bubCCW a i _).sees ur v f).symm
  · have hD := invSeries_mem (Algebra.adjoin k (bubAt k α R a ur i v))
      (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k)
      (q := fun b => ZbubCW a ur i (h i (wordAct (act α) v a) - 1 + b).toNat v)
      (fun b => Algebra.subset_adjoin ⟨_, Or.inl rfl⟩) (n + 1) n
    refine ⟨_, hD, fun f => ?_⟩
    rw [ZccwBub_of_neg a ur i n v (not_le.1 hn), Module.End.mul_apply]
    exact P_apply_of_mem_adjoin a ur v (fun s hs g => P_apply_of_mem_bubAt hs g) hD f

/-- The bubble slide from the left to the right through a strand `E_i` of the colour of the
bubble. -/
theorem bubbleSlide_E_same [HasCoreRel α Q R] [HasLeftRel α h Q c R] {i : I} (hQ₀ : Q i i = 0)
    (a : X) (ur v : List (Letter I)) (B : Module.End k (UFam k α R a))
    (hB : B ∈ bubAt k α R a ur i ((1, i) :: v)) :
    ∃ D ∈ Algebra.adjoin k (insert (ZdotL a ur (1, i) v) (bubAt k α R a ((1, i) :: ur) i v)),
      ∀ f : UFam k α R a, B f = D (P a ur ((1, i) :: v) f) := by
  rw [ZdotL_E]
  obtain ⟨m, rfl | rfl⟩ := hB
  · choose D hD hDf using fun g : ℕ =>
      exists_adjoin_cwBub (α := α) (R := R) h c a ((1, i) :: ur) i g v
    refine ⟨∑ g ∈ Finset.range ((m : ℤ) - h i (wordAct (act α) v a)).toNat,
      (((m : ℤ) - h i (wordAct (act α) v a)).toNat - g) •
        (Zdot a ur i v ^ (((m : ℤ) - h i (wordAct (act α) v a)).toNat - 1 - g) * D g),
      ?_, fun f => ?_⟩
    · exact Subalgebra.sum_mem _ fun g _ => Subalgebra.nsmul_mem _
        (Subalgebra.mul_mem _
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
          (Algebra.adjoin_mono (Set.subset_insert _ _) (hD g))) _
    · rw [ZbubCW_left_eq_sum hQ₀, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [LinearMap.smul_apply, Module.End.mul_apply, hDf, P_cons]
  · refine ⟨ZbubCCW a ((1, i) :: ur) i (m + 2) v -
        2 • (Zdot a ur i v * ZbubCCW a ((1, i) :: ur) i (m + 1) v) +
        Zdot a ur i v ^ 2 * ZbubCCW a ((1, i) :: ur) i m v, ?_, fun f => ?_⟩
    · have hx : Zdot a ur i v ∈ Algebra.adjoin k
          (insert (Zdot a ur i v) (bubAt k α R a ((1, i) :: ur) i v)) :=
        Algebra.subset_adjoin (Set.mem_insert _ _)
      have hb : ∀ b : ℕ, ZbubCCW a ((1, i) :: ur) i b v ∈ Algebra.adjoin k
          (insert (Zdot a ur i v) (bubAt k α R a ((1, i) :: ur) i v)) := fun b =>
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨b, Or.inr rfl⟩)
      exact add_mem (sub_mem (hb _) (nsmul_mem (mul_mem hx (hb _)) 2))
        (mul_mem (pow_mem hx 2) (hb _))
    · have e : ∀ b : ℕ, ZbubCCW a ((1, i) :: ur) i b v (P a ur ((1, i) :: v) f) =
          ZbubCCW a ((1, i) :: ur) i b v f := fun b => by
        rw [← P_cons]
        exact (isSpanOp_bubCCW a i b).sees ((1, i) :: ur) v f
      rw [ZbubCCW_left_eq hQ₀, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.mul_apply, Module.End.mul_apply, e, e, e]

/-- The bubble slide from the right to the left through a strand `E_i` of the colour of the
bubble. -/
theorem bubbleSlide_E_same_right [HasCoreRel α Q R] [HasLeftRel α h Q c R] {i : I}
    (hQ₀ : Q i i = 0) (a : X) (ur v : List (Letter I)) (B : Module.End k (UFam k α R a))
    (hB : B ∈ bubAt k α R a ((1, i) :: ur) i v) :
    ∃ D ∈ Algebra.adjoin k (insert (Zdot a ur i v) (bubAt k α R a ur i ((1, i) :: v))),
      ∀ f : UFam k α R a, B f = D (P a ur ((1, i) :: v) f) := by
  obtain ⟨m, rfl | rfl⟩ := hB
  · refine ⟨ZbubCW a ur i (m + 2) ((1, i) :: v) -
        2 • (Zdot a ur i v * ZbubCW a ur i (m + 1) ((1, i) :: v)) +
        Zdot a ur i v ^ 2 * ZbubCW a ur i m ((1, i) :: v), ?_, fun f => ?_⟩
    · have hx : Zdot a ur i v ∈ Algebra.adjoin k
          (insert (Zdot a ur i v) (bubAt k α R a ur i ((1, i) :: v))) :=
        Algebra.subset_adjoin (Set.mem_insert _ _)
      have hb : ∀ b : ℕ, ZbubCW a ur i b ((1, i) :: v) ∈ Algebra.adjoin k
          (insert (Zdot a ur i v) (bubAt k α R a ur i ((1, i) :: v))) := fun b =>
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨b, Or.inl rfl⟩)
      exact add_mem (sub_mem (hb _) (nsmul_mem (mul_mem hx (hb _)) 2))
        (mul_mem (pow_mem hx 2) (hb _))
    · have e : ∀ b : ℕ, ZbubCW a ur i b ((1, i) :: v) (P a ur ((1, i) :: v) f) =
          ZbubCW a ur i b ((1, i) :: v) f := fun b =>
        (isSpanOp_bubCW a i b).sees ur ((1, i) :: v) f
      rw [ZbubCW_right_eq hQ₀, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.mul_apply, Module.End.mul_apply, e, e, e]
  · choose D hD hDf using fun g : ℕ =>
      exists_adjoin_ccwBub (α := α) (R := R) h c a ur i g ((1, i) :: v)
    refine ⟨∑ g ∈ Finset.range ((m : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat,
      (((m : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat - g) •
        (Zdot a ur i v ^ (((m : ℤ) + h i (wordAct (act α) ((1, i) :: v) a)).toNat - 1 - g) *
          D g), ?_, fun f => ?_⟩
    · exact Subalgebra.sum_mem _ fun g _ => Subalgebra.nsmul_mem _
        (Subalgebra.mul_mem _
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
          (Algebra.adjoin_mono (Set.subset_insert _ _) (hD g))) _
    · rw [ZbubCCW_right_eq_sum hQ₀, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [LinearMap.smul_apply, Module.End.mul_apply, hDf]

/-- Between a cup `η_j` and the cap `ε_j` on its leg `E_j` and the strand `F_j` on its right, a
polynomial in the dot on the leg `E_j` and the bubbles of colour `i` inside the cup is a
polynomial in the dot on the strand `F_j` and the bubbles of colour `i` on its right, applied
after the cap. -/
theorem exists_adjoin_Zunit_Zcounit [HasCoreRel α Q R] (a : X) (ur : List (Letter I))
    (i j : I) (v : List (Letter I)) {D' : Module.End k (UFam k α R a)}
    (hD' : D' ∈ Algebra.adjoin k (insert (Zdot a ((-1, j) :: ur) j ((-1, j) :: v))
      (bubAt k α R a ((-1, j) :: ur) i ((1, j) :: (-1, j) :: v)))) :
    ∃ D ∈ Algebra.adjoin k (insert (ZdotF a ur j v) (bubAt k α R a ((-1, j) :: ur) i v)),
      ∀ G ∈ Algebra.adjoin k (insert (Zdot a ((-1, j) :: ur) j ((-1, j) :: v))
        (bubAt k α R a ((-1, j) :: ur) i ((1, j) :: (-1, j) :: v))), ∀ f : UFam k α R a,
        Zunit a ur j ((-1, j) :: v) (D' (G (Zcounit a ((-1, j) :: ur) j v f))) =
          Zunit a ur j ((-1, j) :: v) (G (Zcounit a ((-1, j) :: ur) j v (D f))) := by
  induction hD' using Algebra.adjoin_induction with
  | mem B hB =>
    rcases hB with rfl | hB
    · -- the dot moves to the other leg of the cup, then over the cap
      refine ⟨ZdotF a ur j v, Algebra.subset_adjoin (Set.mem_insert _ _), fun G hG f => ?_⟩
      have hc : Commute (ZdotF a ur j ((1, j) :: (-1, j) :: v)) G :=
        Algebra.commute_of_mem_adjoin_of_forall_mem_commute hG fun s hs => by
          rcases hs with rfl | hs
          · exact LinearMap.ext fun g =>
              (isCellOp_dotF a j).exch (isCellOp_dotU a j) ur [] ((-1, j) :: v) g
          · obtain ⟨T, hT, rfl, -⟩ := exists_isSpanOp_of_mem_bubAt hs
            exact LinearMap.ext fun g =>
              (isCellOp_dotF a j).isSpanOp.exch hT ur [] ((1, j) :: (-1, j) :: v) g
      rw [← Zunit_ZdotF, ← Module.End.mul_apply (ZdotF a ur j ((1, j) :: (-1, j) :: v)) G,
        hc.eq, Module.End.mul_apply]
      congr 2
      exact (isCellOp_dotF a j).exch (isCellOp_counitU a j) ur [] v f
    · -- a bubble moves over the cap
      obtain ⟨T, hT, rfl, hTmem⟩ := exists_isSpanOp_of_mem_bubAt hB
      refine ⟨T ((-1, j) :: ur) v,
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ (hTmem _ _)), fun G hG f => ?_⟩
      have hc : Commute (T ((-1, j) :: ur) ((1, j) :: (-1, j) :: v)) G :=
        Algebra.commute_of_mem_adjoin_of_forall_mem_commute hG fun s hs => by
          rcases hs with rfl | hs
          · exact LinearMap.ext fun g =>
              hT.exch (isCellOp_dotU a j).isSpanOp ((-1, j) :: ur) [] ((-1, j) :: v) g
          · obtain ⟨T₂, hT₂, rfl, -⟩ := exists_isSpanOp_of_mem_bubAt hs
            exact LinearMap.ext fun g =>
              hT.exch hT₂ ((-1, j) :: ur) [] ((1, j) :: (-1, j) :: v) g
      rw [← Module.End.mul_apply (T ((-1, j) :: ur) ((1, j) :: (-1, j) :: v)) G, hc.eq,
        Module.End.mul_apply]
      congr 2
      exact hT.exch (isCellOp_counitU a j).isSpanOp ((-1, j) :: ur) [] v f
  | algebraMap r =>
    exact ⟨algebraMap k _ r, Subalgebra.algebraMap_mem _ r, fun G hG f => by
      simp only [Module.algebraMap_end_apply, map_smul]⟩
  | add D₁ D₂ _ _ ih₁ ih₂ =>
    obtain ⟨E₁, hE₁, h₁⟩ := ih₁
    obtain ⟨E₂, hE₂, h₂⟩ := ih₂
    exact ⟨E₁ + E₂, add_mem hE₁ hE₂, fun G hG f => by
      simp only [LinearMap.add_apply, map_add, h₁ G hG, h₂ G hG]⟩
  | mul D₁ D₂ _ hD₂ ih₁ ih₂ =>
    obtain ⟨E₁, hE₁, h₁⟩ := ih₁
    obtain ⟨E₂, hE₂, h₂⟩ := ih₂
    refine ⟨E₂ * E₁, mul_mem hE₂ hE₁, fun G hG f => ?_⟩
    rw [Module.End.mul_apply, ← Module.End.mul_apply D₂ G, h₁ (D₂ * G) (mul_mem hD₂ hG),
      Module.End.mul_apply, h₂ G hG, Module.End.mul_apply]

/-- The bubble slide from the left to the right through a strand `F_j` follows from the bubble
slide from the right to the left through a strand `E_j`: the strand `F_j` is the composite
`(η_j F_j) ; (F_j ε_j)`, and the bubble passes under the cup, through its leg `E_j`, and over
the cap. -/
theorem bubbleSlide_F_of_E [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i j : I)
    (v : List (Letter I))
    (H : ∀ B' ∈ bubAt k α R a ((1, j) :: (-1, j) :: ur) i ((-1, j) :: v),
      ∃ D' ∈ Algebra.adjoin k (insert (Zdot a ((-1, j) :: ur) j ((-1, j) :: v))
          (bubAt k α R a ((-1, j) :: ur) i ((1, j) :: (-1, j) :: v))),
        ∀ g : UFam k α R a, B' g = D' (P a ((-1, j) :: ur) ((1, j) :: (-1, j) :: v) g))
    (B : Module.End k (UFam k α R a)) (hB : B ∈ bubAt k α R a ur i ((-1, j) :: v)) :
    ∃ D ∈ Algebra.adjoin k (insert (ZdotL a ur (-1, j) v) (bubAt k α R a ((-1, j) :: ur) i v)),
      ∀ f : UFam k α R a, B f = D (P a ur ((-1, j) :: v) f) := by
  rw [ZdotL_F]
  obtain ⟨T, hT, rfl, hTmem⟩ := exists_isSpanOp_of_mem_bubAt hB
  obtain ⟨D', hD', hD'f⟩ := H (T ((1, j) :: (-1, j) :: ur) ((-1, j) :: v)) (hTmem _ _)
  obtain ⟨D, hD, hDf⟩ := exists_adjoin_Zunit_Zcounit a ur i j v hD'
  refine ⟨D, hD, fun f => ?_⟩
  have ex : Zunit a ur j ((-1, j) :: v) (T ((1, j) :: (-1, j) :: ur) ((-1, j) :: v)
      (Zcounit a ((-1, j) :: ur) j v f)) =
      T ur ((-1, j) :: v) (Zunit a ur j ((-1, j) :: v) (Zcounit a ((-1, j) :: ur) j v f)) :=
    (isCellOp_unitU a j).isSpanOp.exch hT ur [] ((-1, j) :: v) _
  have hP : P a ur ((-1, j) :: v) (D f) = D (P a ur ((-1, j) :: v) f) :=
    P_apply_of_mem_adjoin a ur ((-1, j) :: v) (fun s hs g => by
      rcases hs with rfl | hs
      · rw [P_ZdotF a ur ur j v _ rfl, ZdotF_P a ur ur j v _ rfl]
      · rw [← P_cons]
        exact P_apply_of_mem_bubAt hs g) hD f
  have h1 := hDf 1 (Subalgebra.one_mem _) f
  rw [Module.End.one_apply, Module.End.one_apply, Zunit_Zcounit'] at h1
  calc T ur ((-1, j) :: v) f = T ur ((-1, j) :: v) (P a ur ((-1, j) :: v) f) :=
        (hT.sees ur ((-1, j) :: v) f).symm
    _ = Zunit a ur j ((-1, j) :: v) (T ((1, j) :: (-1, j) :: ur) ((-1, j) :: v)
          (Zcounit a ((-1, j) :: ur) j v f)) := by rw [ex, Zunit_Zcounit']
    _ = Zunit a ur j ((-1, j) :: v) (D' (Zcounit a ((-1, j) :: ur) j v f)) := by
        rw [hD'f, P_Zcounit a _ _ _ _ _ rfl]
    _ = P a ur ((-1, j) :: v) (D f) := h1
    _ = D (P a ur ((-1, j) :: v) f) := hP

/-- The bubble slide from the left to the right through a strand `F_i` of the colour of the
bubble. -/
theorem bubbleSlide_F_same [HasCoreRel α Q R] [HasLeftRel α h Q c R] {i : I} (hQ₀ : Q i i = 0)
    (a : X) (ur v : List (Letter I)) (B : Module.End k (UFam k α R a))
    (hB : B ∈ bubAt k α R a ur i ((-1, i) :: v)) :
    ∃ D ∈ Algebra.adjoin k (insert (ZdotL a ur (-1, i) v) (bubAt k α R a ((-1, i) :: ur) i v)),
      ∀ f : UFam k α R a, B f = D (P a ur ((-1, i) :: v) f) :=
  bubbleSlide_F_of_E a ur i i v
    (fun B' hB' => bubbleSlide_E_same_right hQ₀ a ((-1, i) :: ur) ((-1, i) :: v) B' hB') B hB

/-- The bubble slide through one strand, from the slides of a bubble of colour `i` through the
strands `E_j` of another colour `j`, from the left to the right and from the right to the
left. -/
theorem bubbleSlide_of_ne [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ0 : ∀ i, Q i i = 0)
    (a : X)
    (HL : ∀ i j : I, i ≠ j → ∀ (ur v : List (Letter I)),
      ∀ B ∈ bubAt k α R a ur i ((1, j) :: v),
        ∃ D ∈ Algebra.adjoin k (insert (Zdot a ur j v) (bubAt k α R a ((1, j) :: ur) i v)),
          ∀ f : UFam k α R a, B f = D (P a ur ((1, j) :: v) f))
    (HR : ∀ i j : I, i ≠ j → ∀ (ur v : List (Letter I)),
      ∀ B ∈ bubAt k α R a ((1, j) :: ur) i v,
        ∃ D ∈ Algebra.adjoin k (insert (Zdot a ur j v) (bubAt k α R a ur i ((1, j) :: v))),
          ∀ f : UFam k α R a, B f = D (P a ur ((1, j) :: v) f)) :
    BubbleSlide k α R a := by
  intro ur i l v B hB
  obtain ⟨s, j⟩ := l
  rcases Int.units_eq_one_or s with rfl | rfl
  · by_cases hij : i = j
    · subst hij
      exact bubbleSlide_E_same (hQ0 i) a ur v B hB
    · rw [ZdotL_E]
      exact HL i j hij ur v B hB
  · by_cases hij : i = j
    · subst hij
      exact bubbleSlide_F_same (hQ0 i) a ur v B hB
    · exact bubbleSlide_F_of_E a ur i j v (fun B' hB' => HR i j hij _ _ B' hB') B hB

end Spanning

end KacMoody
