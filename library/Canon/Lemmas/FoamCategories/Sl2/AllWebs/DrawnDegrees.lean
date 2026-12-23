/-
The degrees of the surfaces of foams between all sl2 webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.DrawnStretches

/-!
# The surfaces of foams and their degrees

A combination of foams between two webs is drawn in every closed web in which the lower web is seen
in a large square. The surfaces are composites of membranes and dots, and their degree is that of
the foams.

* `FoamCat.Sl2.AllWebs.exists_mem_compositeValues`: **the surfaces.**
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open FreeAlgebra (ι)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {h : Level} {u v : List Row}

/-! ### Heights -/

/-- The sum of the rows of a composite below a level. -/
theorem sum_drop_append (u v : List Row) (k : ℕ) :
    ((u ++ v).drop k).sum = (u.drop k).sum + (v.drop (k - u.length)).sum := by
  rw [List.drop_append, List.sum_append]

/-- The heights of a web at a level. -/
theorem height_append (i : ℤ) (k : ℕ) :
    height h (u ++ v) (i, u.length + k) = height h v (i, k) := by
  simp [height, show ((u.length : ℤ) + k).toNat = u.length + k by omega]

/-- The heights of a web after the level between two rows has changed. -/
theorem height_change {a b a' b' : Row} (hab : a' + b' = a + b) (p : ℤ × ℤ) :
    height h (u ++ a' :: b' :: v) p = height h (u ++ a :: b :: v) p +
      if p.2 = u.length + 1 then b' p.1 - b p.1 else 0 := by
  simp only [height, sum_drop_append]
  rcases hk : p.2.toNat - u.length with _ | _ | k
  · rw [if_neg (by omega)]
    have := DFunLike.congr_fun hab p.1
    simp only [List.drop_zero, List.sum_cons, ← add_assoc, Finsupp.add_apply] at this ⊢
    omega
  · rw [if_pos (by omega)]
    simp only [List.drop_succ_cons, List.drop_zero, List.sum_cons, Finsupp.add_apply]
    ring
  · rw [if_neg (by omega)]
    simp

/-- The heights of a web after a membrane. -/
theorem height_membrane (h : Level) (u v : List Row) (r' r : Row) (i c : ℤ) (p : ℤ × ℤ) :
    height h (u ++ [r' - single i c, r + single i c] ++ v) p =
      height h (u ++ [r', r] ++ v) p + if p = (i, (u.length : ℤ) + 1) then c else 0 := by
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [height_change (a := r') (b := r) (by abel)]
  simp only [Finsupp.add_apply, add_sub_cancel_left, Finsupp.single_apply, Prod.ext_iff]
  split_ifs <;> first | rfl | omega

/-- A web that does not end at the zero object ends at the level of its heights, and its rows have
labels at most `2`. -/
theorem eq_height_of_wordAct {h' : Level} (hu : wordAct Row.act u (some h) = some h') :
    (h' = fun i => height h u (i, 0)) ∧ ∀ r ∈ u, ∀ i, (r i).natAbs ≤ 2 := by
  classical
  induction u generalizing h' with
  | nil => exact ⟨by simpa [height, eq_comm] using hu, by simp⟩
  | cons r u ih =>
    rw [wordAct_cons] at hu
    rcases hx : wordAct Row.act u (some h) with _ | x
    · rw [hx] at hu
      exact absurd hu (by simp [Row.act])
    · obtain ⟨rfl, hu'⟩ := ih hx
      rw [hx, Row.act] at hu
      split_ifs at hu with hr
      refine ⟨?_, List.forall_mem_cons.2 ⟨fun i => (hr i).2.1, hu'⟩⟩
      rw [← Option.some.inj hu]
      funext i
      simp [height]
      ring

/-- Far on the left and on the right the rows of a web do not change the heights. -/
theorem exists_forall_eq_zero (u : List Row) :
    ∃ N : ℕ, ∀ r ∈ u, ∀ i : ℤ, N < i.natAbs → r i = 0 := by
  induction u with
  | nil => exact ⟨0, by simp⟩
  | cons r u ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N (r.support.sup Int.natAbs), List.forall_mem_cons.2 ⟨fun i hi => ?_,
      fun s hs i hi => hN s hs i (by omega)⟩⟩
    by_contra h
    have := Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 h)
    omega

/-- Two webs between the same levels are the same outside a square. -/
theorem exists_height_eq (huv : u.sum = v.sum) :
    ∃ N : ℕ, ∀ p ∉ box N, height h v p = height h u p := by
  obtain ⟨N, hN⟩ := exists_forall_eq_zero (u ++ v)
  have hsum : ∀ w ⊆ u ++ v, ∀ i : ℤ, N < i.natAbs → w.sum i = 0 := by
    intro w hw i hi
    induction w with
    | nil => rfl
    | cons r w ih =>
      rw [List.cons_subset] at hw
      rw [List.sum_cons, Finsupp.add_apply, ih hw.2, hN r hw.1 i hi, add_zero]
  refine ⟨N + u.length + v.length, fun p hp => ?_⟩
  rw [mem_box] at hp
  rw [height, height]
  by_cases h₁ : N < p.1.natAbs
  · rw [hsum _ (List.Subset.trans (List.drop_subset _ _) (List.subset_append_left ..)) _ h₁,
      hsum _ (List.Subset.trans (List.drop_subset _ _) (List.subset_append_right ..)) _ h₁]
  · rcases le_or_gt p.2 0 with h₂ | h₂
    · rw [Int.toNat_of_nonpos h₂, List.drop_zero, List.drop_zero, huv]
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

/-! ### Surfaces that are drawn in squares -/

/-- The elementary foams `l` lead from the web `W` to the web `W'`, which is the same outside the
square of size `N`: they do so in every closed web in which `W` is seen in this square. Their
composites have the degree `d`. -/
structure Leads (N : ℕ) (W W' : ℤ × ℤ → ℤ) (l : List Move) (d : ℤ) : Prop where
  /-- Nothing changes outside the square. -/
  eq_outside : ∀ p ∉ box N, W' p = W p
  /-- The composites in closed webs. -/
  exists_isComposite : ∀ (H₀ H : ℤ × ℤ →₀ ℤ) (c : ℤ), (∀ p ∈ box N, H₀ p = c + W p) →
    (∀ p, H p = H₀ p + (W' p - W p)) → ∃ T : Continuation H₀ H, IsComposite (box N) l T d

/-- What is drawn in a square is drawn in larger ones. -/
theorem Leads.mono {N n : ℕ} {W W' : ℤ × ℤ → ℤ} {l : List Move} {d : ℤ} (h : Leads N W W' l d)
    (hn : N ≤ n) : Leads n W W' l d :=
  ⟨fun p hp => h.eq_outside p fun h' => hp (box_mono hn h'), fun H₀ H c h₀ hH =>
    (h.exists_isComposite H₀ H c (fun p hp => h₀ p (box_mono hn hp)) hH).imp
      fun _ h => h.mono (box_mono hn)⟩

/-- The combination `F` consists of surfaces of degree `d` from the web `W` to the web `W'`: they
are drawn in every closed web in which `W` is seen in a large square. -/
def IsDrawn (W W' : ℤ × ℤ → ℤ) (F : FreeAlgebra (SymPoly 2 ℤ) Move) (d : ℤ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ (H₀ H : ℤ × ℤ →₀ ℤ) (c : ℤ), (∀ p ∈ box n, H₀ p = c + W p) →
    (∀ p, H p = H₀ p + (W' p - W p)) → ∃ f, (F, f) ∈ compositeValues (box n) H₀ H d

variable {N : ℕ} {W W' W'' : ℤ × ℤ → ℤ} {F G : FreeAlgebra (SymPoly 2 ℤ) Move} {d e : ℤ}

/-- Multiples of the identity. -/
theorem isDrawn_algebraMap (W : ℤ × ℤ → ℤ) {s : SymPoly 2 ℤ} {k : ℕ} (hs : s.1.IsHomogeneous k) :
    IsDrawn W W (algebraMap _ _ s) (2 * k) := by
  refine ⟨0, fun n _ H₀ H c _ hH => ?_⟩
  obtain rfl : H = H₀ := Finsupp.ext fun p => by simp [hH]
  exact ⟨_, Submodule.subset_span ⟨[], _, 0, s, k, .nil, hs, zero_add _,
    Prod.ext (by simp [Algebra.algebraMap_eq_smul_one]) rfl⟩⟩

/-- The empty surface. -/
theorem isDrawn_one (W : ℤ × ℤ → ℤ) : IsDrawn W W 1 0 := by
  simpa using isDrawn_algebraMap W (s := 1) (k := 0) (MvPolynomial.isHomogeneous_one _ _)

/-- Composites of elementary foams. -/
theorem Leads.isDrawn {l : List Move} (h : Leads N W W' l d) :
    IsDrawn W W' (l.map (ι _)).prod d := by
  refine ⟨N, fun n hn H₀ H c h₀ hH => ?_⟩
  obtain ⟨T, hT⟩ := (h.mono hn).exists_isComposite H₀ H c h₀ hH
  exact ⟨_, Submodule.subset_span ⟨l, T, d, 1, 0, hT, MvPolynomial.isHomogeneous_one _ _, by simp,
    Prod.ext (one_smul _ _).symm rfl⟩⟩

/-- Sums of surfaces. -/
theorem IsDrawn.add (hF : IsDrawn W W' F d) (hG : IsDrawn W W' G d) : IsDrawn W W' (F + G) d := by
  obtain ⟨N, hN⟩ := hF
  obtain ⟨N', hN'⟩ := hG
  refine ⟨max N N', fun n hn H₀ H c h₀ hH => ?_⟩
  obtain ⟨f, hf⟩ := hN n (le_of_max_le_left hn) H₀ H c h₀ hH
  obtain ⟨f', hf'⟩ := hN' n (le_of_max_le_right hn) H₀ H c h₀ hH
  exact ⟨f + f', add_mem hf hf'⟩

/-- Multiples of surfaces. -/
theorem IsDrawn.smul (a : ℤ) (hF : IsDrawn W W' F d) : IsDrawn W W' (a • F) d := by
  obtain ⟨N, hN⟩ := hF
  refine ⟨N, fun n hn H₀ H c h₀ hH => ?_⟩
  obtain ⟨f, hf⟩ := hN n hn H₀ H c h₀ hH
  exact ⟨a • f, Submodule.smul_mem _ a hf⟩

/-- **Composites of surfaces.** -/
theorem IsDrawn.mul (hWW' : ∃ N : ℕ, ∀ p ∉ box N, W' p = W p) (hF : IsDrawn W W' F d)
    (hG : IsDrawn W' W'' G e) : IsDrawn W W'' (F * G) (d + e) := by
  obtain ⟨M, hM⟩ := hWW'
  obtain ⟨N, hN⟩ := hF
  obtain ⟨N', hN'⟩ := hG
  refine ⟨max N N', fun n hn H₀ H c h₀ hH => ?_⟩
  obtain ⟨H₁, hH₁⟩ := exists_replaced H₀ hM
  obtain ⟨f, hf⟩ := hN n (le_of_max_le_left hn) H₀ H₁ c h₀ hH₁
  obtain ⟨g, hg⟩ := hN' n (le_of_max_le_right hn) H₁ H c
    (fun p hp => by rw [hH₁, h₀ p hp]; ring) (fun p => by rw [hH₁, hH]; ring)
  exact exists_mul_mem_compositeValues hf hg

/-! ### Elementary foams -/

/-- A dot on an edge. -/
theorem exists_leads_dot {s : Segment} (hs : W (leftBrick s) ≠ W (rightBrick s)) :
    ∃ n, Leads n W W [.dot s] 2 := by
  have hbox : ∃ n : ℕ, leftBrick s ∈ box n ∧ rightBrick s ∈ box n := by
    obtain ⟨⟨i, j⟩, k⟩ := s
    obtain ⟨n, hn⟩ : ∃ n, n = i.natAbs + j.natAbs + 1 := ⟨_, rfl⟩
    refine ⟨n, ?_⟩
    simp only [mem_box]
    fin_cases k <;> simp [leftBrick, rightBrick] <;> omega
  obtain ⟨n, hl, hr⟩ := hbox
  refine ⟨n, fun _ _ => rfl, fun H₀ H c h₀ hH => ?_⟩
  obtain rfl : H = H₀ := Finsupp.ext fun p => by simp [hH]
  obtain ⟨e, rfl⟩ := exists_segmentOf_eq (H := H) (s := s) (by
    rw [jump, h₀ _ hl, h₀ _ hr]
    omega)
  exact ⟨_, by simpa using (IsComposite.nil (R := box n)).dot e hl hr⟩

/-- A membrane at a brick. -/
theorem exists_leads_membrane {q : ℤ × ℤ} {c : ℤ} (hc : c.natAbs = 1 ∨ c.natAbs = 2)
    (hW' : ∀ p, W' p = W p + if p = q then c else 0) : ∃ n, Leads n W W' [.membrane q c]
      (if c.natAbs = 1 then ((Finset.univ.filter fun k : Fin 6 =>
        Odd (W (hexNeighbour q k) - W (hexNeighbour q (k - 1)))).card / 2 : ℕ) - 1 else 0) := by
  have hq : q ∈ box (q.1.natAbs + q.2.natAbs) := mem_box.2 (by omega)
  refine ⟨q.1.natAbs + q.2.natAbs + 1, fun p hp => ?_, fun H₀ H e h₀ hH => ?_⟩
  · rw [hW', if_neg (by rintro rfl; exact hp (box_subset_box_succ _ hq)), add_zero]
  obtain rfl : H = H₀ + single q c := Finsupp.ext fun p => by
    rw [hH, hW', Finsupp.add_apply, Finsupp.single_apply]
    simp only [eq_comm (a := q)]
    ring
  obtain ⟨S, hS⟩ := exists_membrane H₀ q (δ := c) (by omega)
  have := (IsComposite.nil (R := box (q.1.natAbs + q.2.natAbs + 1))).membrane (c := c)
    (box_subset_box_succ _ hq) (by rw [Int.abs_eq_natAbs]; omega) rfl hS
  simp only [thinDegree, h₀ _ (hexNeighbour_mem_box hq _), add_sub_add_left_eq_sub, zero_add,
    Int.abs_eq_natAbs, Nat.cast_eq_one] at this
  exact ⟨_, this⟩

/-- **A level is repeated**, or no longer so. -/
theorem exists_leads_rows (hv : (wordAct Row.act v (some h)).isSome) :
    ∃ n, Leads n (height h (u ++ v)) (height h (u ++ 0 :: v)) (rowsDown v (u.length + 1)) 0 ∧
      Leads n (height h (u ++ 0 :: v)) (height h (u ++ v)) (rowsUp v (u.length + 1)) 0 := by
  let φ := algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
  have hφ : φ (MvPolynomial.X 0) ≠ φ (MvPolynomial.X 1) := (IsFractionRing.injective _ _).ne
    ((MvPolynomial.X_injective (R := ℤ)).ne (show (0 : Fin 2) ≠ 1 by decide))
  obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1 hv
  have hle := (eq_height_of_wordAct hh').2
  obtain ⟨N, hN⟩ := exists_forall_eq_zero v
  obtain ⟨M, hM⟩ := exists_height_eq (h := h) (u := u ++ v) (v := u ++ 0 :: v) (by simp)
  obtain ⟨n, hn⟩ : ∃ n, n = N + M + u.length + v.length + 1 := ⟨_, rfl⟩
  have hv' : ∀ r ∈ v, ∀ i ∈ r.support, (r i).natAbs ≤ 2 ∧ |i| < n := fun r hr i hi => by
    refine ⟨hle r hr i, ?_⟩
    have : ¬ N < i.natAbs := fun h => Finsupp.mem_support_iff.1 hi (hN r hr i h)
    rw [Int.abs_eq_natAbs]
    omega
  have hout : ∀ p ∉ box n, height h (u ++ 0 :: v) p = height h (u ++ v) p := fun p hp =>
    hM p fun h => hp (box_mono (by omega) h)
  refine ⟨n, ⟨hout, fun H₀ H c h₀ hH => ?_⟩, fun p hp => (hout p hp).symm, fun H₀ H c h₀ hH => ?_⟩
  · obtain ⟨e, -, he⟩ := exists_stretchEquiv hφ hv' (by rw [List.length_append]; omega) h₀ hH
    exact he.exists_isComposite
  · obtain ⟨e, -, he⟩ := exists_stretchEquiv (u := u) (h := h) (H := H) (H' := H₀) (c := c) hφ
      hv' (by rw [List.length_append]; omega) (fun p hp => by rw [hH, h₀ p hp]; ring)
      fun p => by rw [hH]; ring
    exact he.exists_isComposite_symm

/-- The value of the sphere with three dots has degree `4`. -/
theorem isHomogeneous_sphereValue : sphereValue.1.IsHomogeneous 2 :=
  ((MvPolynomial.isHomogeneous_X_pow 0 2).add
    ((MvPolynomial.isHomogeneous_X _ 0).mul (MvPolynomial.isHomogeneous_X _ 1))).add
      (MvPolynomial.isHomogeneous_X_pow 1 2)

/-- The rows of an elementary foam have the same sum. -/
theorem Piece.sum_eq {s t : List Row} (P : Piece s t) : s.sum = t.sum := by
  cases P <;> simp

/-- **The surface of an elementary foam** that is not a sphere consists of membranes, or it is a
dot. -/
theorem exists_leads_layer {l : Layer Row Gen} (hreg : l.2.1.reg = wordAct Row.act l.2.2 (some h))
    (hs : l.2.1.1.2 ≠ ⟨[], [], .sphere⟩) : ∃ (n : ℕ) (w : List Move),
      (draw (ι ℤ l) = (w.map (ι _)).prod ∨ draw (ι ℤ l) = -(w.map (ι _)).prod) ∧
        Leads n (height h (l.1 ++ l.2.1.dom ++ l.2.2)) (height h (l.1 ++ l.2.1.cod ++ l.2.2)) w
          l.2.1.degree := by
  obtain ⟨u, ⟨⟨h', s, t, P⟩, hP⟩, v⟩ := l
  rw [draw, FreeAlgebra.lift_ι_apply]
  simp only [Gen.dom, Gen.cod, Gen.degree, Gen.reg] at hreg hs ⊢
  have hv : (wordAct Row.act v (some h)).isSome := by rw [← hreg]; rfl
  obtain ⟨rfl, -⟩ := eq_height_of_wordAct hreg.symm
  have hlev : ∀ (i : ℤ) (k : ℕ),
      height h (u ++ s ++ v) (i, (u.length : ℤ) + k) = height h (s ++ v) (i, k) :=
    fun i k => by rw [List.append_assoc, height_append]
  have hdot : ∀ s : Segment, -ι (SymPoly 2 ℤ) (Move.dot s) = -([Move.dot s].map (ι _)).prod :=
    fun s => by rw [List.map_singleton, List.prod_singleton]
  obtain ⟨-, -, hP⟩ := hP
  cases P with
  | sphere => exact (hs rfl).elim
  | dot i =>
    have h₀ := hlev i 0
    have h₁ := hlev (i - 1) 0
    simp only [Nat.cast_zero, add_zero, List.nil_append] at h₀ h₁ hP
    obtain ⟨n, hn⟩ := exists_leads_dot (W := height h (u ++ [] ++ v)) (s := ((i, u.length), 1)) (by
      simp only [leftBrick, rightBrick, h₀, h₁]
      omega)
    exact ⟨n, _, .inr (hdot _), hn⟩
  | rowDot r i t =>
    have h₀ := hlev i 0
    have h₁ := hlev i 1
    have h₂ := hlev (i + 1) 0
    simp only [Nat.cast_zero, Nat.cast_one, add_zero] at h₀ h₁ h₂
    cases t
    · obtain ⟨n, hn⟩ := exists_leads_dot (W := height h (u ++ [r] ++ v))
        (s := ((i, u.length + 1), 0)) (by
          simp only [leftBrick, rightBrick, add_sub_cancel_right, h₀, h₁]
          simp [height] at hP ⊢
          omega)
      exact ⟨n, _, .inr (hdot _), hn⟩
    · obtain ⟨n, hn⟩ := exists_leads_dot (W := height h (u ++ [r] ++ v))
        (s := ((i + 1, u.length), 2)) (by
          simp only [leftBrick, rightBrick, add_sub_cancel_right, h₁, h₂]
          simp [height] at hP ⊢
          omega)
      exact ⟨n, _, .inr (hdot _), hn⟩
  | stretch =>
    rw [List.append_nil, List.append_assoc]
    obtain ⟨n, hn, -⟩ := exists_leads_rows (u := u) hv
    exact ⟨n, _, .inl rfl, hn⟩
  | shrink =>
    rw [List.append_nil, List.append_assoc]
    obtain ⟨n, -, hn⟩ := exists_leads_rows (u := u) hv
    exact ⟨n, _, .inl rfl, hn⟩
  | membrane r' r i c =>
    have hring : ∀ k, height h (u ++ [r', r] ++ v) (hexNeighbour (i, (u.length : ℤ) + 1) k) =
        ring (fun j => height h v (j, 0) + r j + r' j) (fun j => height h v (j, 0) + r j)
          (fun j => height h v (j, 0)) i k := fun k => by
      have h₀ := fun i => hlev i 0
      have h₁ := fun i => hlev i 1
      have h₂ := fun i => hlev i 2
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero] at h₀ h₁ h₂
      have e : (u.length : ℤ) + 1 + 1 = u.length + 2 := by ring
      fin_cases k <;> simp only [hexNeighbour, ring, Matrix.cons_val, Fin.reduceFinMk,
        add_sub_cancel_right, e, h₀, h₁, h₂] <;> simp [height, add_comm, add_left_comm]
    obtain ⟨n, hn⟩ := exists_leads_membrane hP (height_membrane h u v r' r i c)
    simp only [hring] at hn
    exact ⟨n, _, .inl (by simp [Piece.draw]), hn⟩

/-- **The surface of an elementary foam** between webs. -/
theorem isDrawn_layer {l : Layer Row Gen} (hreg : l.2.1.reg = wordAct Row.act l.2.2 (some h)) :
    IsDrawn (height h (l.1 ++ l.2.1.dom ++ l.2.2)) (height h (l.1 ++ l.2.1.cod ++ l.2.2))
      (draw (ι ℤ l)) l.2.1.degree := by
  by_cases hs : l.2.1.1.2 = ⟨[], [], .sphere⟩
  · obtain ⟨u, ⟨⟨h', P⟩, hP⟩, v⟩ := l
    subst hs
    rw [draw, FreeAlgebra.lift_ι_apply]
    have := isDrawn_algebraMap (height h (u ++ [] ++ v)) isHomogeneous_sphereValue
    rwa [show 2 * ((2 : ℕ) : ℤ) = 4 from rfl] at this
  · obtain ⟨n, w, hw | hw, hn⟩ := exists_leads_layer hreg hs
    · exact hw ▸ hn.isDrawn
    · rw [hw, ← neg_one_zsmul]
      exact hn.isDrawn.smul (-1)

/-- **The surface of a diagram** of elementary foams. -/
theorem isDrawn_diagram {D : List (Layer Row Gen)}
    (hD : IsDiag Row.act Gen.reg Gen.dom Gen.cod (some h) u v D) : u.sum = v.sum ∧
      IsDrawn (height h u) (height h v) (draw (D.map (ι ℤ)).prod) (layersDeg Gen.degree D) := by
  induction D generalizing u with
  | nil =>
    obtain rfl := isDiag_nil_iff.1 hD
    exact ⟨rfl, by simpa using isDrawn_one _⟩
  | cons l D ih =>
    obtain ⟨hreg, -, rfl, hD'⟩ := isDiag_cons_iff.1 hD
    have e : (l.1 ++ l.2.1.dom ++ l.2.2).sum = (l.1 ++ l.2.1.cod ++ l.2.2).sum := by
      simp only [List.sum_append, Gen.dom, Gen.cod, l.2.1.1.2.2.2.sum_eq]
    obtain ⟨h₁, h₂⟩ := ih hD'
    rw [List.map_cons, List.prod_cons, map_mul, layersDeg_cons]
    exact ⟨e.trans h₁, (isDrawn_layer hreg).mul (exists_height_eq e) h₂⟩

/-- **The surfaces of a combination of foams** of degree `d` have this degree. They can be drawn in
every closed web in which the lower web is seen in a large square. -/
theorem exists_mem_compositeValues {σ : Cell}
    (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v)
    (hd : σ ∈ PreCell.homogeneousPart ℤ Gen.degree d) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (H₀ H : ℤ × ℤ →₀ ℤ) (c : ℤ), (∀ p ∈ box n, H₀ p = c + height h u p) →
      (∀ p, H p = H₀ p + (height h v p - height h u p)) →
        ∃ f, (draw σ, f) ∈ compositeValues (box n) H₀ H d := by
  suffices key : ∀ σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) u v,
      IsDrawn (height h u) (height h v) (draw (proj ℤ Gen.degree d σ)) d by
    have := key σ hσ
    rwa [proj_of_mem hd, if_pos rfl] at this
  have h0 : IsDrawn (height h u) (height h v) (draw 0) d :=
    ⟨0, fun n _ H₀ H c _ _ => ⟨0, by rw [map_zero]; exact zero_mem _⟩⟩
  intro σ hσ
  induction hσ using Submodule.span_induction with
  | mem σ h =>
    obtain ⟨D, hD, rfl⟩ := h
    rw [proj_of_mem (prod_mem_homogeneousPart D)]
    split_ifs with h
    exacts [h ▸ (isDrawn_diagram hD).2, h0]
  | zero => rwa [map_zero]
  | add σ τ _ _ h h' =>
    rw [map_add, map_add]
    exact h.add h'
  | smul a σ _ h =>
    rw [map_smul, map_smul]
    exact h.smul a

end FoamCat.Sl2.AllWebs
