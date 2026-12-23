import Canon.Lemmas.FareySet.FlipCover
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.ChartChange
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.CuspAction
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.QuadValues
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SquareCorners
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SquareFactor
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SquareRun

/-!
# A diagonal exchange is a run of mutations

Let two ideal triangulations of a punctured surface without self-folded faces differ by the
exchange of a diagonal, lifted to a Farey set.  Then the exchange matrix of the second is that of
the first after the mutations of the flip of the square, and where these are regular they carry
the coordinates of every framed local system in the first chart to those in the second.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_isRunBetween_diagonalExchange`: one exchange.
-/

open Cluster Cluster.FlipSeed Surface FockGoncharov Filter Topology FareySet
open FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

/-- The positive weights of a vertex inside a triangle. -/
theorem faceWeight_mem_tripleIndex {m : ℕ} {p : TriangleVertex m}
    (hp : ∀ i, faceWeight p i ≠ 0) :
    faceWeight p ∈ (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := by
  refine Finset.mem_filter.2 ⟨Finset.Nat.mem_antidiagonalTuple.2 ?_, hp⟩
  rw [Fin.sum_univ_three]
  exact sum_faceWeight p 0

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M}
  {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] {p : X → ↥((P : Set M)ᶜ)}
  {C : Type*} [CircularOrder C] {G : Type*} [Group G] [MulAction G C] [MulAction G X]
  {cusp : C → Filter X} {ι : Type*} {n m : ℕ} {U : FareySet.IdealTriangulation G p cusp ι}
  {μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
  {i : ι} {a b c d : C} {f₁ f₂ : Fin n} {k₁ k₂ : Fin 3} {K : Type v} [Field K]
  {Φ : C → Flag K m} {x : InnerVertex μ.side m → K}

omit [CompactSpace M] [T2Space M] [CircularOrder C] in
/-- The values inside a face, read from a turn `j` of one of its lifted corners. -/
theorem faceValues_rotate_eq_vertexCoordinate {F : C → Flag K m} {v a b : C} {f : Fin n}
    {k : Fin 3} (hπv : π (v, a, b) = (f, k))
    (hF : ∀ w, faceValues μ x (π (v, a, b)).1 w =
      vertexCoordinate ![F v, F a, F b] fun i => w.1 ((π (v, a, b)).2 + i))
    {j : Fin 3} {q : TriangleVertex m} (hq : ∀ i, faceWeight q i ≠ 0) {w : InnerVertex μ.side m}
    (hw : w.1 = Quot.mk _ (f, rotate (k + j) q)) :
    x w = vertexCoordinate (fun i => ![F v, F a, F b] (j + i)) (faceWeight q) := by
  have hq' : ∀ i, faceWeight (rotate (k + j) q) i ≠ 0 := fun i => by
    obtain ⟨l, rfl⟩ : ∃ l, l + (k + j) = i := ⟨i - (k + j), sub_add_cancel _ _⟩
    rw [faceWeight_rotate]
    exact hq l
  rw [hπv] at hF
  rw [← faceValues_eq (x := x) (w := ⟨_, faceWeight_mem_tripleIndex hq'⟩) hw rfl, hF,
    vertexCoordinate_rotate _ j (by have := sum_faceWeight q 0; simpa using this) hq]
  refine congrArg _ (funext fun i => ?_)
  show faceWeight (rotate (k + j) q) (k + i) = faceWeight q (i - j)
  rw [show k + i = i - j + (k + j) by abel, faceWeight_rotate]

omit [CompactSpace M] [T2Space M] in
/-- The values of the chart at the points inside the square are those of the four flags. -/
theorem chartValue_eq_quadStart (hm : 2 ≤ m) (hf : f₁ ≠ f₂) (h₁ : π (b, d, a) = (f₁, k₁))
    (h₂ : π (d, b, c) = (f₂, k₂)) (hbda : IsCorner U.label b d a) (hdbc : IsCorner U.label d b c)
    (hv : ∀ v a b, IsCorner U.label v a b → IsGenericTriple ![Φ v, Φ a, Φ b] ∧
      ∀ w, faceValues μ x (π (v, a, b)).1 w =
        vertexCoordinate ![Φ v, Φ a, Φ b] fun i => w.1 ((π (v, a, b)).2 + i))
    (hs : ∀ v a b c, IsCorner U.label v a b → IsCorner U.label a v c → ∀ t, 0 < t → t < m →
      sideValues μ x (π (v, a, b)) t = edgeCoordinate ![Φ v, Φ c, Φ a, Φ b] t)
    (Gf : Fin 4 → GL (Fin m) K)
    (hG : (Gf 0 : Flag K m) = Φ b ∧ (Gf 1 : Flag K m) = Φ c ∧ (Gf 2 : Flag K m) = Φ d ∧
      (Gf 3 : Flag K m) = Φ a)
    (hgen₁ : IsGenericTriple ![(Gf 2 : Flag K m), Gf 3, Gf 0])
    (hgen₂ : IsGenericTriple ![(Gf 0 : Flag K m), Gf 1, Gf 2])
    {u : QuadPoint m} (hu : IsInner (m : ℤ) u.1) {w : InnerVertex μ.side m}
    (hw : w.1 = SideFlip.squareMap μ.side f₁ k₁ f₂ k₂ hm u) :
    x w = quadStart Gf u := by
  obtain ⟨g0, g1, g2, g3⟩ := hG
  obtain ⟨a1, a2, -, -⟩ := fin_three_shift k₁
  rcases SideFlip.exists_label (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) hm u with
    ⟨q, hq, hqu⟩ | ⟨q, hq, hqu⟩ <;> rw [SideFlip.squareMap, hq] at hw
  · obtain rfl : u = firstLabel q := Subtype.ext hqu.symm
    have := q.valid
    by_cases hz : q.z = 0
    · have e₁ : faceWeight (rotate (k₁ + 1) q) (k₁ + 2) = q.z := by
        rw [← a1, faceWeight_rotate_one]
      have e₂ : faceWeight (rotate (k₁ + 1) q) k₁ = q.y := by
        have h := faceWeight_rotate_two (k₁ + 1) q
        rwa [a2] at h
      have h := sideValues_eq (x := x) hw (e₁.trans hz)
      rw [e₂, ← h₁, hs b d a c hbda hdbc q.y (by omega) (by omega)] at h
      rw [← h, ← g0, ← g1, ← g2, ← g3, quadStart_diagonal hm hgen₁ hgen₂ hz]
    · have hq' : ∀ i, faceWeight q i ≠ 0 := fun i => by
        simp only [IsInner, firstLabel, firstPoint] at hu
        fin_cases i <;> simp [faceWeight] <;> omega
      rw [faceValues_rotate_eq_vertexCoordinate h₁ (hv b d a hbda).2 (j := 1) hq' hw]
      have e : (fun i => ![Φ b, Φ d, Φ a] (1 + i)) =
          ![(Gf 2 : Flag K m), Gf 3, Gf 0] := by
        funext i
        fin_cases i <;> simp [g0, g2, g3]
      rw [e, quadStart_firstLabel_inner hm hgen₁ hgen₂ hq']
  · obtain rfl : u = secondLabel q := Subtype.ext hqu.symm
    have := q.valid
    by_cases hz : q.z = 0
    · rw [quadVertex, dif_pos (secondLabel q).2,
        dif_pos (show (secondLabel q).1.2 ≤ 0 by simp only [secondLabel, secondPoint]; omega)] at hq
      exact absurd (congrArg Prod.fst hq) hf
    · have hq' : ∀ i, faceWeight q i ≠ 0 := fun i => by
        simp only [IsInner, secondLabel, secondPoint] at hu
        fin_cases i <;> simp [faceWeight] <;> omega
      rw [faceValues_rotate_eq_vertexCoordinate h₂ (hv d b c hdbc).2 (j := 1) hq' hw]
      have e : (fun i => ![Φ d, Φ b, Φ c] (1 + i)) =
          ![(Gf 0 : Flag K m), Gf 1, Gf 2] := by
        funext i
        fin_cases i <;> simp [g0, g1, g2]
      rw [e, quadStart_secondLabel_inner hm hgen₁ hgen₂ hq']

/-- Replacing the third flag of the first face multiplies an edge function by the quotient of
the ratios of that face. -/
theorem edgeCoordinate_replace {K : Type v} [Field K] {m : ℕ} (A : PGL(m, K))
    (Xg Zg Tg Sg : GL (Fin m) K) (Y : Flag K m)
    (hS : IsGenericTriple ![(Xg : Flag K m), Zg, Sg]) {t : ℕ}
    (ht : 0 < t) (htm : t < m) :
    edgeCoordinate ![A • (Xg : Flag K m), Y, A • (Zg : Flag K m), A • (Tg : Flag K m)] t =
      sideFactor Xg.1 Zg.1 Tg.1 t / sideFactor Xg.1 Zg.1 Sg.1 t *
        edgeCoordinate ![A • (Xg : Flag K m), Y, A • (Zg : Flag K m), A • (Sg : Flag K m)] t := by
  obtain ⟨Yg, hY⟩ := QuotientGroup.mk_surjective (A⁻¹ • Y)
  have key : ∀ T : GL (Fin m) K,
      edgeCoordinate ![A • (Xg : Flag K m), Y, A • (Zg : Flag K m), A • (T : Flag K m)] t =
        (-1) ^ (m + 1) * (sideFactor Xg.1 Zg.1 T.1 t * sideFactor Zg.1 Xg.1 Yg.1 (m - t)) := by
    intro T
    rw [← edgeCoordinate_eq_mul_sideFactor Xg Yg Zg T ht htm, ← edgeCoordinate_smul A⁻¹]
    refine congrArg (edgeCoordinate · t) (funext fun i => ?_)
    fin_cases i <;> simp [hY]
  have hne : sideFactor Xg.1 Zg.1 Sg.1 t ≠ 0 :=
    sideFactor_ne_zero ((isGenericFrames_iff ![Xg, Zg, Sg]).2 (by
      convert hS using 1
      funext i
      fin_cases i <;> rfl)) ht htm
  rw [key, key]
  field_simp

omit [CompactSpace M] [T2Space M] in
/-- **At a corner of the exchanged square** the edge function of the old corner changes by the
factor of the square at the old side. -/
theorem edgeCoordinate_eq_squareFactor_mul (hm : 2 ≤ m) (h : U.IsFlippableSquare i a b c d)
    (hπ : IsCornerMap G U.label μ.side π) (hf : f₁ ≠ f₂) (h₁ : π (b, d, a) = (f₁, k₁))
    (h₂ : π (d, b, c) = (f₂, k₂))
    (hgen : ∀ v a b, IsCorner U.label v a b → IsGenericTriple ![Φ v, Φ a, Φ b])
    (hA : ∀ g : G, ∃ A : PGL(m, K), ∀ c, Φ (g • c) = A • Φ c) (Gf : Fin 4 → GL (Fin m) K)
    (hG : (Gf 0 : Flag K m) = Φ b ∧ (Gf 1 : Flag K m) = Φ c ∧ (Gf 2 : Flag K m) = Φ d ∧
      (Gf 3 : Flag K m) = Φ a)
    (ψ : QuadPoint m → K)
    (hψ₁ : ∀ q : TriangleVertex m, q.y = 0 → ψ (firstLabel q) =
      sideFactor (Gf 2).1 (Gf 3).1 (Gf 1).1 q.x / sideFactor (Gf 2).1 (Gf 3).1 (Gf 0).1 q.x)
    (hψ₂ : ∀ q : TriangleVertex m, q.x = 0 → ψ (firstLabel q) =
      sideFactor (Gf 3).1 (Gf 0).1 (Gf 1).1 q.z / sideFactor (Gf 3).1 (Gf 0).1 (Gf 2).1 q.z)
    (hψ₃ : ∀ q : TriangleVertex m, q.y = 0 → ψ (secondLabel q) =
      sideFactor (Gf 0).1 (Gf 1).1 (Gf 3).1 q.x / sideFactor (Gf 0).1 (Gf 1).1 (Gf 2).1 q.x)
    (hψ₄ : ∀ q : TriangleVertex m, q.x = 0 → ψ (secondLabel q) =
      sideFactor (Gf 1).1 (Gf 2).1 (Gf 3).1 q.z / sideFactor (Gf 1).1 (Gf 2).1 (Gf 0).1 q.z)
    {v x y : C} (hc : IsCorner (U.flipLabel i a c) v x y)
    (hd : ¬ ∃ g : G, s(v, x) = s(g • a, g • c)) :
    ∃ y₀, IsCorner U.label v x y₀ ∧
      DiagonalExchange.perm f₁ k₁ f₂ k₂ (flipCorner G π a b c d (v, x, y)) = π (v, x, y₀) ∧
      ∀ (Y : Flag K m) (r : TriangleVertex m), faceWeight r ((π (v, x, y₀)).2 + 2) = 0 →
        edgeCoordinate ![Φ v, Y, Φ x, Φ y] (faceWeight r (π (v, x, y₀)).2) =
          SideFlip.squareFactor hm f₁ k₁ f₂ k₂ ψ ((π (v, x, y₀)).1, r) *
            edgeCoordinate ![Φ v, Y, Φ x, Φ y₀] (faceWeight r (π (v, x, y₀)).2) := by
  have := U.isFareyAction
  obtain ⟨y₀, hy₀, hperm, hcases⟩ := exists_oldCorner h hπ h₁ h₂ hf hc hd
  refine ⟨y₀, hy₀, hperm, fun Y r hr => ?_⟩
  obtain ⟨hbda, hdbc⟩ := isCorner_oldDiagonal h
  obtain ⟨g0, g1, g2, g3⟩ := hG
  have hne : faceWeight r (π (v, x, y₀)).2 ≠ 0 := fun e => by
    have := eq_of_faceWeight_eq_zero e hr
    generalize (π (v, x, y₀)).2 = j at this
    fin_cases j <;> simp at this
  have htm := faceWeight_lt r (π (v, x, y₀)).2
  have hne' : faceWeight r ((π (v, x, y₀)).2 + 1) ≠ 0 := fun e => by
    have := sum_faceWeight r (π (v, x, y₀)).2
    omega
  rcases hcases with ⟨rfl, -, hn₁, hn₂⟩ | ⟨g, hg⟩
  · rw [SideFlip.squareFactor_of_ne hm ψ hn₁ hn₂, one_mul]
  obtain ⟨A, hA⟩ := hA g
  obtain ⟨a1, a2, a3, a4⟩ := fin_three_shift k₁
  obtain ⟨b1, b2, b3, b4⟩ := fin_three_shift k₂
  rcases hg with ⟨hp, -, hπ₀⟩ | ⟨hp, -, hπ₀⟩ | ⟨hp, -, hπ₀⟩ | ⟨hp, -, hπ₀⟩ <;>
    simp only [Prod.smul_mk, Prod.mk.injEq] at hp <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hp <;>
    rw [hπ₀] at hr hne hne' htm ⊢ <;>
    [obtain ⟨q, rfl⟩ := (rotate (k₁ + 1)).surjective r;
      obtain ⟨q, rfl⟩ := (rotate (k₁ + 1)).surjective r;
      obtain ⟨q, rfl⟩ := (rotate (k₂ + 1)).surjective r;
      obtain ⟨q, rfl⟩ := (rotate (k₂ + 1)).surjective r]
  · simp only [faceWeight_rotate_self, faceWeight_rotate_two] at hr hne hne' htm ⊢
    rw [show (f₁, rotate (k₁ + 1) q) = SideFlip.oldFirst f₁ k₁ q from rfl,
      SideFlip.squareFactor_oldFirst hm ψ hf, hψ₁ q hr]
    simp only [hA, ← g0, ← g1, ← g2, ← g3]
    refine edgeCoordinate_replace A _ _ _ _ Y ?_ (Nat.pos_of_ne_zero hne) htm
    convert (hgen b d a hbda).rotate 1 using 1
    funext j
    fin_cases j <;> simp [g0, g2, g3]
  · have e₁ : faceWeight (rotate (k₁ + 1) q) (k₁ + 2) = q.z := by
      rw [← a1]
      exact faceWeight_rotate_one _ q
    simp only [a4, e₁, faceWeight_rotate_self] at hr hne hne' htm ⊢
    rw [show (f₁, rotate (k₁ + 1) q) = SideFlip.oldFirst f₁ k₁ q from rfl,
      SideFlip.squareFactor_oldFirst hm ψ hf, hψ₂ q hr]
    simp only [hA, ← g0, ← g1, ← g2, ← g3]
    refine edgeCoordinate_replace A _ _ _ _ Y ?_ (Nat.pos_of_ne_zero hne) htm
    convert (hgen b d a hbda).rotate 2 using 1
    funext j
    fin_cases j <;> simp [g0, g2, g3]
  · have e₁ : faceWeight (rotate (k₂ + 1) q) (k₂ + 1 + 1) = q.z := faceWeight_rotate_one _ q
    simp only [faceWeight_rotate_self, faceWeight_rotate_two, e₁] at hr hne hne' htm ⊢
    rw [show (f₂, rotate (k₂ + 1) q) = SideFlip.oldSecond f₂ k₂ q from rfl,
      SideFlip.squareFactor_oldSecond hm ψ hf hne', hψ₃ q hr]
    simp only [hA, ← g0, ← g1, ← g2, ← g3]
    refine edgeCoordinate_replace A _ _ _ _ Y ?_ (Nat.pos_of_ne_zero hne) htm
    convert (hgen d b c hdbc).rotate 1 using 1
    funext j
    fin_cases j <;> simp [g0, g1, g2]
  · have e₁ : faceWeight (rotate (k₂ + 1) q) (k₂ + 2) = q.z := by
      rw [← b1]
      exact faceWeight_rotate_one _ q
    simp only [b4, e₁, faceWeight_rotate_self] at hr hne hne' htm ⊢
    rw [show (f₂, rotate (k₂ + 1) q) = SideFlip.oldSecond f₂ k₂ q from rfl,
      SideFlip.squareFactor_oldSecond hm ψ hf hne, hψ₄ q hr]
    simp only [hA, ← g0, ← g1, ← g2, ← g3]
    refine edgeCoordinate_replace A _ _ _ _ Y ?_ (Nat.pos_of_ne_zero hne) htm
    convert (hgen d b c hdbc).rotate 2 using 1
    funext j
    fin_cases j <;> simp [g0, g1, g2]

/-- An edge function read from the other side. -/
theorem edgeCoordinate_swap {K : Type v} [Field K] {m : ℕ} (F : Fin 4 → Flag K m) {t : ℕ}
    (ht : 0 < t) (htm : t < m) :
    edgeCoordinate ![F 2, F 3, F 0, F 1] (m - t) = edgeCoordinate ![F 0, F 1, F 2, F 3] t := by
  choose g hg using fun j => QuotientGroup.mk_surjective (F j)
  simp only [← hg]
  rw [edgeCoordinate_eq_mul_sideFactor _ _ _ _ (by omega) (by omega),
    edgeCoordinate_eq_mul_sideFactor _ _ _ _ ht htm, Nat.sub_sub_self htm.le]
  ring

/-- The vertex function of a translated and turned triple. -/
theorem vertexCoordinate_translate {K : Type v} [Field K] {m : ℕ} (A : PGL(m, K))
    (F : Fin 3 → Flag K m) (j k : Fin 3) (w : TripleIndex m) :
    vertexCoordinate (fun l => A • F (j + l)) (fun l => w.1 (k + j + l)) =
      vertexCoordinate F fun l => w.1 (k + l) := by
  have hw := Finset.mem_filter.1 w.2
  have hsum : w.1 (k + j) + w.1 (k + j + 1) + w.1 (k + j + 2) = m := by
    have h3 := Finset.Nat.mem_antidiagonalTuple.1 hw.1
    rw [Fin.sum_univ_three] at h3
    generalize k + j = l
    fin_cases l <;> simp <;> omega
  rw [vertexCoordinate_smul A fun l => F (j + l),
    vertexCoordinate_rotate F j (by simpa using hsum) fun l => hw.2 _]
  refine congrArg _ (funext fun l => congrArg w.1 ?_)
  abel

/-- **A diagonal exchange is a run of mutations**: the exchange of a flippable square of a lifted
triangulation without self-folded faces, before and after, joins the two triangulations by a
run. -/
theorem exists_isRunBetween_diagonalExchange (h : U.IsFlippableSquare i a b c d)
    (hπ : IsCornerMap G U.label μ.side π) (hL : HasFaceLifts p cusp U.label μ π) (hm : 2 ≤ m)
    (hμ : ∀ f, Function.Injective (μ.side f)) (hf : (π (b, d, a)).1 ≠ (π (d, b, c)).1)
    (hd : μ.side (π (b, d, a)).1 (π (b, d, a)).2 = μ.side (π (d, b, c)).1 (π (d, b, c)).2)
    (hμ' : ∀ f, Function.Injective ((μ.diagonalExchange hf hd).side f)) :
    ∃ (ks : List (InnerVertex μ.side m))
      (σ : InnerVertex (μ.diagonalExchange hf hd).side m ≃ InnerVertex μ.side m),
      IsRunBetween μ (μ.diagonalExchange hf hd) m ks σ := by
  classical
  have := U.isFareyAction
  obtain ⟨_, _, -, hout, c1, c2, c3, c4⟩ :=
    h.corner_map_flipLabel μ π hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff
  have hπ' : IsCornerMap G (U.flipLabel i a c) (μ.diagonalExchange hf hd).side
      (flipCorner G π a b c d) := ⟨c1, c2, c3, c4⟩
  have hL' : HasFaceLifts p cusp (U.flipLabel i a c) (μ.diagonalExchange hf hd)
      (flipCorner G π a b c d) :=
    h.lift_flipLabel μ π hπ.eq_iff hf hd hout hL
  set f₁ := (π (b, d, a)).1
  set k₁ := (π (b, d, a)).2
  set f₂ := (π (d, b, c)).1
  set k₂ := (π (d, b, c)).2
  have h₁ : π (b, d, a) = (f₁, k₁) := rfl
  have h₂ : π (d, b, c) = (f₂, k₂) := rfl
  obtain ⟨hbda, hdbc⟩ := isCorner_oldDiagonal h
  have hside : ∀ q : Fin n × Fin 3, (μ.diagonalExchange hf hd).side q.1 q.2 =
      μ.side (DiagonalExchange.perm f₁ k₁ f₂ k₂ q).1 (DiagonalExchange.perm f₁ k₁ f₂ k₂ q).2 :=
    fun q => DiagonalExchange.flipSide_eq k₁ k₂ μ.side hf q
  have hne₁ : μ.side f₁ (k₁ + 2) ≠ μ.side f₂ (k₂ + 1) := fun e => by
    have e₁ := hside (f₁, k₁ + 1)
    have e₂ := hside (f₁, k₁ + 2)
    rw [DiagonalExchange.perm_fst_add_one k₁ k₂ hf] at e₁
    rw [DiagonalExchange.perm_fst_add_two k₁ k₂ hf] at e₂
    exact absurd (hμ' f₁ (e₁.trans (e.trans e₂.symm))) (by simp)
  have hne₂ : μ.side f₂ (k₂ + 2) ≠ μ.side f₁ (k₁ + 1) := fun e => by
    have e₁ := hside (f₂, k₂ + 1)
    have e₂ := hside (f₂, k₂ + 2)
    rw [DiagonalExchange.perm_snd_add_one k₁ k₂ hf] at e₁
    rw [DiagonalExchange.perm_snd_add_two k₁ k₂] at e₂
    exact absurd (hμ' f₂ (e₁.trans (e.trans e₂.symm))) (by simp)
  set σ : InnerVertex (μ.diagonalExchange hf hd).side m ≃ InnerVertex μ.side m :=
    SideFlip.innerVertexEquiv hf hd μ.side_le_two
  refine ⟨SideFlip.flipRun hm hf hd μ.sideLeTwo, σ, ?_, fun K _ L x hx hreg => ?_⟩
  · exact SideFlip.isSeedRun_flip hm hf hd μ.sideLeTwo (hμ _) (hμ _) hne₁ hne₂
      (SideFlip.isBoundaryTracked hf hd)
  obtain ⟨z₀⟩ : Nonempty X := inferInstance
  have hp : Continuous p := U.isQuotientCoveringMap.isCoveringMap.continuous
  obtain ⟨Φ, hΦ⟩ := exists_cuspFlags U μ L hp z₀
  have hA : ∀ g : G, ∃ A : PGL(m, K), ∀ c, Φ (g • c) = A • Φ c := exists_smul_cuspFlags U hΦ
  have hadj : ∀ q q', μ.IsMate q q' → ∃ v a b c, IsCorner U.label v a b ∧
      IsCorner U.label a v c ∧ π (v, a, b) = q ∧ π (a, v, c) = q' := fun q q' hq =>
    exists_adjacent_corners hπ U.label_smul U.exists_smul_eq U.not_crosses
      U.isFareyAction.btw_smul hq
  obtain ⟨hv, hs⟩ := (hasInnerCoordinates_iff_cuspFlags U hπ hL hadj hΦ x).1 hx
  -- frames of the four flags of the square
  choose fr hfr using fun v : C => QuotientGroup.mk_surjective (Φ v)
  set Gf : Fin 4 → GL (Fin m) K := ![fr b, fr c, fr d, fr a] with hGf
  have hG : (Gf 0 : Flag K m) = Φ b ∧ (Gf 1 : Flag K m) = Φ c ∧ (Gf 2 : Flag K m) = Φ d ∧
      (Gf 3 : Flag K m) = Φ a := ⟨hfr b, hfr c, hfr d, hfr a⟩
  obtain ⟨g0, g1, g2, g3⟩ := hG
  set y₀ : QuadPoint m → K := quadStart Gf
  have hgen₁ : IsGenericTriple ![(Gf 2 : Flag K m), Gf 3, Gf 0] := by
    convert (hv b d a hbda).1.rotate 1 using 1
    funext j
    fin_cases j <;> simp [g0, g2, g3]
  have hgen₂ : IsGenericTriple ![(Gf 0 : Flag K m), Gf 1, Gf 2] := by
    convert (hv d b c hdbc).1.rotate 1 using 1
    funext j
    fin_cases j <;> simp [g0, g1, g2]
  have hy₀ : ∀ u, y₀ u ≠ 0 := fun u => Finset.prod_ne_zero_iff.2 fun _ _ =>
    zpow_ne_zero _ (stageMinor_zero_ne_zero Gf hgen₁ hgen₂ _)
  set xh : Quot (VertexGlued μ.side m) → K := fun w =>
    if hw : ∀ a, Quot.mk _ a = w → ∀ k : Fin 3, faceWeight a.2 (k + 2) = 0 →
        ∃ q : Fin n × Fin 3, q ≠ (a.1, k) ∧ μ.side q.1 q.2 = μ.side a.1 k
      then x ⟨w, hw⟩ else 1 with hxh
  have hxh' : x = fun w : InnerVertex μ.side m => xh w.1 := by
    funext w
    simp only [hxh]
    rw [dif_pos w.2]
    rfl
  rw [hxh'] at hreg
  have hxy : ∀ u : QuadPoint m, IsInner (m : ℤ) u.1 →
      xh (SideFlip.squareMap μ.side f₁ k₁ f₂ k₂ hm u) = y₀ u := fun u hu => by
    set w : InnerVertex μ.side m := ⟨_, SideFlip.isInner_squareMap hm hd hf μ.sideLeTwo hu⟩
    exact (congrFun hxh' w).symm.trans
      (chartValue_eq_quadStart hm hf h₁ h₂ hbda hdbc hv hs Gf ⟨g0, g1, g2, g3⟩ hgen₁ hgen₂ hu rfl)
  obtain ⟨hregq, hrun⟩ := SideFlip.xMutationRun_flipRun_eq_mul hm hf μ hd (hμ _) (hμ _) hne₁ hne₂
    (x := xh) (y := y₀) hy₀ hxy hreg
  rw [← hxh'] at hreg hrun
  obtain ⟨hne_end, hflip⟩ :=
    quadFlip hm (quadFrames Gf) (stageMinor_zero_ne_zero Gf hgen₁ hgen₂) hregq
  set y₁ : QuadPoint m → K := quadEnd Gf
  replace hrun : ∀ w : InnerVertex μ.side m, _ = xh w.1 *
      ∏ j with SideFlip.squareMap μ.side f₁ k₁ f₂ k₂ hm j = w.1, y₁ j / y₀ j := fun w =>
    (hrun w).trans (congrArg (fun f : QuadPoint m → K => xh w.1 *
      ∏ j with SideFlip.squareMap μ.side f₁ k₁ f₂ k₂ hm j = w.1, f j / y₀ j) hflip)
  set ψ : QuadPoint m → K := fun u => y₁ u / y₀ u
  set run : InnerVertex μ.side m → K :=
    xMutationRun (mTriangulationExchange μ m) (SideFlip.flipRun hm hf hd μ.sideLeTwo) x
  have hrun' : ∀ w : InnerVertex μ.side m, run w = x w *
      ∏ j with SideFlip.squareMap μ.side f₁ k₁ f₂ k₂ hm j = w.1, ψ j := fun w =>
    (hrun w).trans (congrArg (· * _) (congrFun hxh' w).symm)
  have hval : ∀ (w : InnerVertex μ.side m) (u : QuadPoint m), IsInner (m : ℤ) u.1 →
      w.1 = SideFlip.squareMap μ.side f₁ k₁ f₂ k₂ hm u → run w = y₁ u := fun w u hu hw => by
    have hfib : ({j | SideFlip.squareMap μ.side f₁ k₁ f₂ k₂ hm j = w.1} : Finset (QuadPoint m)) =
        {u} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hw]
      exact ⟨SideFlip.eq_of_squareMap_eq hm hd hf μ.sideLeTwo hu, fun e => e ▸ rfl⟩
    rw [hrun', hfib, Finset.prod_singleton,
      chartValue_eq_quadStart hm hf h₁ h₂ hbda hdbc hv hs Gf ⟨g0, g1, g2, g3⟩ hgen₁ hgen₂ hu hw]
    exact mul_div_cancel₀ _ (hy₀ u)
  refine (hasInnerCoordinates_iff_cuspFlags U hπ' hL'
    (fun q q' hq => exists_adjacent_corners_flip h hπ' hq) hΦ (run ∘ σ)).2 ⟨?_, ?_⟩
  -- the faces
  · intro v x' y hc
    rcases flipCorner_cases h hπ h₁ h₂ hc with ⟨j, g, hp', hπv⟩ | ⟨j, g, hp', hπv⟩ |
      ⟨hold, hπv, hn₁, hn₂⟩
    · obtain ⟨A, hA⟩ := hA g
      have hflags : ![Φ v, Φ x', Φ y] =
          fun l => A • ![(Gf 1 : Flag K m), Gf 3, Gf 0] (j + l) := by
        fin_cases j <;> simp only [newCorner, rotCorner, Prod.smul_mk, Prod.mk.injEq,
          Function.iterate_zero, id, Function.iterate_succ,
          Function.comp_apply, Bool.false_eq_true, if_false] at hp' <;>
          obtain ⟨rfl, rfl, rfl⟩ := hp' <;> funext l <;> fin_cases l <;>
          simp [hA, g0, g1, g3]
      have hnew := (isGenericTriple_of_stageMinor Gf hne_end).1
      refine ⟨hflags ▸ isGenericTriple_smul (hnew.rotate j) A, fun w => ?_⟩
      rw [hπv, hflags]
      refine Eq.trans ?_ (vertexCoordinate_translate A
        ![(Gf 1 : Flag K m), Gf 3, Gf 0] j k₁ w).symm
      set w' := innerFaceVertex (μ.diagonalExchange hf hd) f₁ w
      obtain ⟨r', hw', hr'⟩ : ∃ r, w'.1 = Quot.mk _ (f₁, r) ∧ faceWeight r = w.1 :=
        ⟨_, rfl, faceWeight_weightVertex _ _ _⟩
      obtain ⟨r, rfl⟩ := (rotate k₁).surjective r'
      have hr : ∀ l, w.1 (k₁ + l) = faceWeight r l := fun l => by
        rw [← hr', add_comm, faceWeight_rotate]
      have hpos : ∀ l, faceWeight r l ≠ 0 := fun l => hr l ▸ (Finset.mem_filter.1 w.2).2 _
      refine (hval (σ w') (Flip.lower firstLabel secondLabel r) ?_ ?_).trans ?_
      · exact (isInner_flipLabel r).2.2 ⟨hpos 0, hpos 1⟩
      · exact (congrArg (SideFlip.vertexEquiv hf hd μ.side_le_two) hw').trans
          (SideFlip.vertexEquiv_lower hm hd hf μ.sideLeTwo r)
      · simp only [hr]
        exact quadEnd_lowerLabel_inner hm hne_end hpos
    · obtain ⟨A, hA⟩ := hA g
      have hflags : ![Φ v, Φ x', Φ y] =
          fun l => A • ![(Gf 3 : Flag K m), Gf 1, Gf 2] (j + l) := by
        fin_cases j <;> simp only [newCorner, rotCorner, Prod.smul_mk, Prod.mk.injEq,
          Function.iterate_zero, id, Function.iterate_succ,
          Function.comp_apply, if_true] at hp' <;>
          obtain ⟨rfl, rfl, rfl⟩ := hp' <;> funext l <;> fin_cases l <;>
          simp [hA, g1, g2, g3]
      have hnew := (isGenericTriple_of_stageMinor Gf hne_end).2
      refine ⟨hflags ▸ isGenericTriple_smul (hnew.rotate j) A, fun w => ?_⟩
      rw [hπv, hflags]
      refine Eq.trans ?_ (vertexCoordinate_translate A
        ![(Gf 3 : Flag K m), Gf 1, Gf 2] j k₂ w).symm
      set w' := innerFaceVertex (μ.diagonalExchange hf hd) f₂ w
      obtain ⟨r', hw', hr'⟩ : ∃ r, w'.1 = Quot.mk _ (f₂, r) ∧ faceWeight r = w.1 :=
        ⟨_, rfl, faceWeight_weightVertex _ _ _⟩
      obtain ⟨r, rfl⟩ := (rotate k₂).surjective r'
      have hr : ∀ l, w.1 (k₂ + l) = faceWeight r l := fun l => by
        rw [← hr', add_comm, faceWeight_rotate]
      have hpos : ∀ l, faceWeight r l ≠ 0 := fun l => hr l ▸ (Finset.mem_filter.1 w.2).2 _
      refine (hval (σ w') (Flip.upper firstLabel secondLabel r) ?_ ?_).trans ?_
      · exact (isInner_flipLabel r).1.2 ⟨hpos 0, hpos 1⟩
      · exact (congrArg (SideFlip.vertexEquiv hf hd μ.side_le_two) hw').trans
          (SideFlip.vertexEquiv_upper hm hd hf μ.sideLeTwo r)
      · simp only [hr]
        exact quadEnd_upperLabel_inner hm hne_end hpos
    · refine ⟨(hv _ _ _ hold).1, fun w => ?_⟩
      rw [hπv]
      refine (SideFlip.faceValues_diagonalExchange hf hd run hn₁ hn₂ w).trans ?_
      rw [← (hv _ _ _ hold).2 w]
      show run _ = x _
      rw [hrun', show (innerFaceVertex μ (π (v, x', y)).1 w).1 =
          Quot.mk _ ((π (v, x', y)).1, _) from rfl,
        SideFlip.prod_squareMap_of_inside hm ψ μ.sideLeTwo
          (a := ((π (v, x', y)).1, _)) (fun k => by
            rw [faceWeight_weightVertex]; exact (Finset.mem_filter.1 w.2).2 k),
        SideFlip.squareFactor_of_ne hm ψ hn₁ hn₂, mul_one]
  -- the sides
  · intro v x' y z hc hc' t ht htm
    obtain ⟨Gc, hGc⟩ := exists_centreFlags (μ.diagonalExchange hf hd) L
    have hmate := (sideQuad_eq_smul U hΦ hGc hπ' hL' hc hc').1
    by_cases hdiag : ∃ g : G, s(v, x') = s(g • a, g • c)
    · obtain ⟨g, ⟨hp', hq, -⟩ | ⟨hp', hq, -⟩⟩ := flipCorner_diag_adjacent h h₁ h₂ hc hc' hdiag <;>
        simp only [Prod.smul_mk, Prod.mk.injEq] at hp' <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := hp' <;>
        obtain ⟨A, hA⟩ := hA g <;> rw [hq] at hmate ⊢
      · set w' := innerSideVertex (μ.diagonalExchange hf hd) (f₁, k₁) ⟨_, hmate⟩ ht htm
        obtain ⟨r', hw', hr'⟩ : ∃ r, w'.1 = Quot.mk _ (f₁, r) ∧
            faceWeight r = sideWeight m k₁ t := ⟨_, rfl, faceWeight_weightVertex _ _ _⟩
        obtain ⟨r, rfl⟩ := (rotate k₁).surjective r'
        have hry : r.y = 0 := by
          rw [← faceWeight_rotate_two k₁ r, hr', sideWeight_add_two]
        have hrx : r.x = t := by rw [← faceWeight_rotate_self k₁ r, hr', sideWeight_self]
        refine (dif_pos ⟨ht, htm, _, hmate⟩).trans
          ((hval (σ w') (Flip.lower firstLabel secondLabel r) ?_ ?_).trans ?_)
        · exact (isInner_flipLabel r).2.2 (by have := r.valid; omega)
        · exact (congrArg (SideFlip.vertexEquiv hf hd μ.side_le_two) hw').trans
            (SideFlip.vertexEquiv_lower hm hd hf μ.sideLeTwo r)
        · refine (quadEnd_lower_diagonal hm hne_end hry).trans ?_
          rw [hrx, ← edgeCoordinate_smul A]
          refine congrArg (edgeCoordinate · t) (funext fun l => ?_)
          fin_cases l <;> simp [hA, g0, g1, g2, g3]
      · set w' := innerSideVertex (μ.diagonalExchange hf hd) (f₂, k₂) ⟨_, hmate⟩ ht htm
        obtain ⟨r', hw', hr'⟩ : ∃ r, w'.1 = Quot.mk _ (f₂, r) ∧
            faceWeight r = sideWeight m k₂ t := ⟨_, rfl, faceWeight_weightVertex _ _ _⟩
        obtain ⟨r, rfl⟩ := (rotate k₂).surjective r'
        have hry : r.y = 0 := by
          rw [← faceWeight_rotate_two k₂ r, hr', sideWeight_add_two]
        have hrx : r.x = t := by rw [← faceWeight_rotate_self k₂ r, hr', sideWeight_self]
        refine (dif_pos ⟨ht, htm, _, hmate⟩).trans
          ((hval (σ w') (Flip.upper firstLabel secondLabel r) ?_ ?_).trans ?_)
        · exact (isInner_flipLabel r).1.2 (by have := r.valid; omega)
        · exact (congrArg (SideFlip.vertexEquiv hf hd μ.side_le_two) hw').trans
            (SideFlip.vertexEquiv_upper hm hd hf μ.sideLeTwo r)
        · refine (quadEnd_upper_diagonal hm hne_end hry).trans ?_
          rw [hrx, ← edgeCoordinate_smul A]
          refine congrArg (edgeCoordinate · t) (funext fun l => ?_)
          fin_cases l <;> simp [hA, g0, g1, g2, g3]
    · have hψ₁ : ∀ q : TriangleVertex m, q.y = 0 → ψ (firstLabel q) =
          sideFactor (Gf 2).1 (Gf 3).1 (Gf 1).1 q.x /
            sideFactor (Gf 2).1 (Gf 3).1 (Gf 0).1 q.x := fun q hq => by
        simp only [ψ, y₁, y₀, quadEnd_west_north hm hne_end hq,
          quadStart_west_north hm hgen₁ hgen₂ hq]
      have hψ₂ : ∀ q : TriangleVertex m, q.x = 0 → ψ (firstLabel q) =
          sideFactor (Gf 3).1 (Gf 0).1 (Gf 1).1 q.z /
            sideFactor (Gf 3).1 (Gf 0).1 (Gf 2).1 q.z := fun q hq => by
        simp only [ψ, y₁, y₀, quadEnd_west_south hm hne_end hq,
          quadStart_west_south hm hgen₁ hgen₂ hq]
        exact mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))
      have hψ₃ : ∀ q : TriangleVertex m, q.y = 0 → ψ (secondLabel q) =
          sideFactor (Gf 0).1 (Gf 1).1 (Gf 3).1 q.x /
            sideFactor (Gf 0).1 (Gf 1).1 (Gf 2).1 q.x := fun q hq => by
        simp only [ψ, y₁, y₀, quadEnd_east_south hm hne_end hq,
          quadStart_east_south hm hgen₁ hgen₂ hq]
      have hψ₄ : ∀ q : TriangleVertex m, q.x = 0 → ψ (secondLabel q) =
          sideFactor (Gf 1).1 (Gf 2).1 (Gf 3).1 q.z /
            sideFactor (Gf 1).1 (Gf 2).1 (Gf 0).1 q.z := fun q hq => by
        simp only [ψ, y₁, y₀, quadEnd_east_north hm hne_end hq,
          quadStart_east_north hm hgen₁ hgen₂ hq]
      have hdiag' : ¬ ∃ g : G, s(x', v) = s(g • a, g • c) := by
        rwa [Sym2.eq_swap]
      have hq₁ : flipCorner G π a b c d (v, x', y) ≠ (f₁, k₁) := fun e =>
        hdiag ((flipCorner_eq_diag_iff h hπ h₁ h₂ hf hc).1 (Or.inl e))
      have hq₂ : flipCorner G π a b c d (v, x', y) ≠ (f₂, k₂) := fun e =>
        hdiag ((flipCorner_eq_diag_iff h hπ h₁ h₂ hf hc).1 (Or.inr e))
      obtain ⟨y', hy', hperm, hfac⟩ := edgeCoordinate_eq_squareFactor_mul hm h hπ hf h₁ h₂
        (fun v a b h => (hv v a b h).1) hA Gf ⟨g0, g1, g2, g3⟩ ψ hψ₁ hψ₂ hψ₃ hψ₄ hc hdiag
      obtain ⟨z', hz', -, hfac'⟩ := edgeCoordinate_eq_squareFactor_mul hm h hπ hf h₁ h₂
        (fun v a b h => (hv v a b h).1) hA Gf ⟨g0, g1, g2, g3⟩ ψ hψ₁ hψ₂ hψ₃ hψ₄ hc' hdiag'
      obtain ⟨Gc₀, hGc₀⟩ := exists_centreFlags μ L
      have hmate₀ := (sideQuad_eq_smul U hΦ hGc₀ hπ hL hy' hz').1
      refine (SideFlip.sideValues_diagonalExchange hf hd run hq₁ hq₂ hmate ht htm).trans ?_
      rw [hperm]
      set w₀ := innerSideVertex μ (π (v, x', y')) ⟨_, hmate₀⟩ ht htm
      obtain ⟨r, hw₀, hr⟩ : ∃ r, w₀.1 = Quot.mk _ ((π (v, x', y')).1, r) ∧
          faceWeight r = sideWeight m (π (v, x', y')).2 t :=
        ⟨_, rfl, faceWeight_weightVertex _ _ _⟩
      set w₁ := innerSideVertex μ (π (x', v, z')) ⟨_, hmate₀.symm⟩
        (show 0 < m - t by omega) (show m - t < m by omega)
      obtain ⟨r', -, hr'⟩ : ∃ r, w₁.1 = Quot.mk _ ((π (x', v, z')).1, r) ∧
          faceWeight r = sideWeight m (π (x', v, z')).2 (m - t) :=
        ⟨_, rfl, faceWeight_weightVertex _ _ _⟩
      have e := hfac (Φ z) r (by rw [hr, sideWeight_add_two])
      have e' := hfac' (Φ y') r' (by rw [hr', sideWeight_add_two])
      rw [hr, sideWeight_self] at e
      rw [hr', sideWeight_self] at e'
      have hswap : ∀ z, edgeCoordinate ![Φ x', Φ y', Φ v, Φ z] (m - t) =
          edgeCoordinate ![Φ v, Φ z, Φ x', Φ y'] t := fun z =>
        edgeCoordinate_swap ![Φ v, Φ z, Φ x', Φ y'] ht htm
      rw [hswap, hswap] at e'
      refine (dif_pos ⟨ht, htm, _, hmate₀⟩).trans ?_
      rw [hrun', hw₀, SideFlip.prod_squareMap_of_glued hm ψ μ.sideLeTwo hmate₀.1 hmate₀.2
        (p := r) (r := r') (by rw [hr, sideWeight_add_two]) (by rw [hr', sideWeight_add_two])
        (by rw [hr', hr, sideWeight_self]; simp [sideWeight]), e, e',
        ← hs v x' y' z' hy' hz' t ht htm]
      rw [show sideValues μ x (π (v, x', y')) t = x w₀ from dif_pos ⟨ht, htm, _, hmate₀⟩]
      ring

end GarsideBaxter.DonaldsonThomas
