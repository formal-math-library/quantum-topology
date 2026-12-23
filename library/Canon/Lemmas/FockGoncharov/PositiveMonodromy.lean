/-
The monodromy of a framed local system with positive coordinates is real, faithful and discrete.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Lemmas.FockGoncharov.Atlas.CornerFlag
import Canon.Lemmas.FockGoncharov.Atlas.FlagFrame
import Canon.Lemmas.FockGoncharov.PositiveProduct
import Canon.Lemmas.FockGoncharov.ReducedRoute

/-!
# The monodromy of positive framed local systems

Each side of a triangle gives a frame of the fibre at its midpoint.  Along a reduced route the
transport is, in these frames, a product of positive triangular real matrices, so the monodromy at
the midpoint of a side lies, apart from the identity, in a closed set that misses the identity.

## Main statement

* `FockGoncharov.exists_discreteFaithful_monodromy`.
-/

open Surface Filter Topology Matrix
open scoped MatrixGroups

namespace FockGoncharov

universe u

/-! ### Real transition matrices -/

variable {m : ℕ}

/-- A relation between two frames with a real matrix gives one in `PGL_m`. -/
theorem exists_complexify_eq {g g' : Fin 3 → GL (Fin m) ℂ} (hm : 0 < m)
    (hg : IsGenericFrames fun i => (g i : Matrix (Fin m) (Fin m) ℂ))
    (hg' : IsGenericFrames fun i => (g' i : Matrix (Fin m) (Fin m) ℂ)) {κ : ℂ}
    {N : Matrix (Fin m) (Fin m) ℝ}
    (h : frameMatrix (fun i => (g' i : Matrix (Fin m) (Fin m) ℂ)) =
      κ • (complexMatrix N * frameMatrix fun i => (g i : Matrix (Fin m) (Fin m) ℂ))) :
    ∃ M : GL (Fin m) ℝ, (M : Matrix (Fin m) (Fin m) ℝ) = N ∧
      projFrameOf g' = complexify (M : RealPGL m) * projFrameOf g := by
  have h0 := det_frameMatrix_ne_zero hg
  have h1 := det_frameMatrix_ne_zero hg'
  have hN : N.det ≠ 0 := fun hd => by
    apply h1
    rw [h, Matrix.det_smul, Matrix.det_mul, complexMatrix, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, hd]
    simp
  refine ⟨GeneralLinearGroup.mkOfDetNeZero N hN, rfl, ?_⟩
  rw [projFrameOf, dif_pos h1, projFrameOf, dif_pos h0]
  show _ = ProjGenLinGroup.mk (GeneralLinearGroup.map Complex.ofRealHom
    (GeneralLinearGroup.mkOfDetNeZero N hN)) * _
  rw [← map_mul]
  exact frameMatrix_eq_smul (κ := κ) (by rw [Units.val_mul]; exact h) hm

/-- A non-negative class. -/
def IsNonnegClass (P : RealPGL m) : Prop :=
  ∃ g : GL (Fin m) ℝ, (g : RealPGL m) = P ∧ ∀ i j, 0 ≤ (g : Matrix (Fin m) (Fin m) ℝ) i j

/-- A class of a step. -/
def IsStepClass (P : RealPGL m) : Prop :=
  ∃ g : GL (Fin m) ℝ, (g : RealPGL m) = P ∧ IsPositiveStep (g : Matrix (Fin m) (Fin m) ℝ)

/-- A class of a crossing. -/
def IsCrossingClass (P : RealPGL m) : Prop :=
  ∃ g : GL (Fin m) ℝ, (g : RealPGL m) = P ∧ IsCrossing (g : Matrix (Fin m) (Fin m) ℝ)

theorem mk_eq_of_eq_smul {A B : GL (Fin m) ℝ} {κ : ℝ} (hm : 0 < m)
    (h : (A : Matrix (Fin m) (Fin m) ℝ) = κ • (B : Matrix (Fin m) (Fin m) ℝ)) :
    (A : RealPGL m) = (B : RealPGL m) :=
  frameMatrix_eq_smul h hm

theorem IsCrossingClass.inv {P : RealPGL m} (h : IsCrossingClass P) (hm : 0 < m) :
    IsCrossingClass P⁻¹ := by
  obtain ⟨g, rfl, hg⟩ := h
  obtain ⟨S', hS', hSS'⟩ := hg.exists_inverse
  have hs : ((-1 : ℝ) ^ (m - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd : S'.det ≠ 0 := fun hd => by
    have := congrArg Matrix.det hSS'
    rw [Matrix.det_mul, hd, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ hs this.symm
  refine ⟨GeneralLinearGroup.mkOfDetNeZero S' hd, ?_, hS'⟩
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← QuotientGroup.mk_mul]
  refine (mk_eq_of_eq_smul (B := 1) hm (κ := (-1 : ℝ) ^ (m - 1)) ?_).trans (QuotientGroup.mk_one _)
  rw [Units.val_mul]
  exact hSS'

theorem IsStepClass.isNonnegClass {P : RealPGL m} (h : IsStepClass P) : IsNonnegClass P := by
  obtain ⟨g, hg, hg'⟩ := h
  exact ⟨g, hg, hg'.nonneg⟩

theorem IsNonnegClass.mul {P Q : RealPGL m} (hP : IsNonnegClass P) (hQ : IsNonnegClass Q) :
    IsNonnegClass (P * Q) := by
  obtain ⟨g, rfl, hg⟩ := hP
  obtain ⟨h, rfl, hh⟩ := hQ
  refine ⟨g * h, rfl, fun i j => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hg i k) (hh k j)

theorem isNonnegClass_one : IsNonnegClass (1 : RealPGL m) :=
  ⟨1, rfl, fun i j => by rw [Units.val_one, Matrix.one_apply]; split_ifs <;> norm_num⟩

/-! ### The local system -/

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {L : FramedLocalSystem ℂ m P}

variable (T L) in
/-- The flags at the corners of every face, seen from the midpoint of each of its sides. -/
noncomputable def sideFlags (G : F → Fin 3 → Flag ℂ m) (s : F × Fin 3) : Fin 3 → Flag ℂ m :=
  fun i => classTransport L.localSystem (T.faceClass s.1 triangleCentre (triangleMid s.2)) • G s.1 (s.2 + i)

variable (T L) in
/-- The change of coordinates from the fibre at the midpoint of a side to its frame. -/
noncomputable def sideFrame (G : F → Fin 3 → Flag ℂ m) (s : F × Fin 3) : PGL(m, ℂ) :=
  projFrame (sideFlags T L G s)

/-- The three frames of a positive face, read from any side. -/
theorem exists_positive_rotation {G : Fin 3 → Flag ℂ m} {r : {a // a ∈
      (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0} → ℝ}
    (hG : IsGenericTriple G) (hr : ∀ a, 0 < r a)
    (hX : ∀ a, (r a : ℂ) = vertexCoordinate G a) (g : Fin 3 → GL (Fin m) ℂ)
    (hg : ∀ i, (g i : Flag ℂ m) = G i) (k : Fin 3) :
    IsPositiveFrames fun i => (g (k + i) : Matrix (Fin m) (Fin m) ℂ) := by
  obtain rfl : G = fun i => (g i : Flag ℂ m) := funext fun i => (hg i).symm
  have h0 : IsPositiveFrames fun i => (g i : Matrix (Fin m) (Fin m) ℂ) := by
    refine ⟨(isGenericFrames_iff g).2 hG, fun a b c ha hb hc h => ?_⟩
    refine ⟨r ⟨![a, b, c], ?_⟩, hr _, ?_⟩
    · rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
      refine ⟨h, fun i => ?_⟩
      fin_cases i <;> simp <;> omega
    rw [hX, vertexCoordinate_mk, HigherTeichmuller.vertexXRatio]
    have e : ∀ (w : Fin 3 → ℕ) (x y z : ℕ), w 0 = x → w 1 = y → w 2 = z → x + y + z = m →
        HigherTeichmuller.wedgeMinor (HigherTeichmuller.colFrames g) w =
          frameMinor (fun i => (g i : Matrix (Fin m) (Fin m) ℂ)) x y z := by
      rintro w x y z rfl rfl rfl hw
      exact wedgeMinor_three g w hw
    rw [e _ (a - 1) (b + 1) c ?_ ?_ ?_ (by omega), e _ a (b - 1) (c + 1) ?_ ?_ ?_ (by omega),
      e _ (a + 1) b (c - 1) ?_ ?_ ?_ (by omega), e _ (a + 1) (b - 1) c ?_ ?_ ?_ (by omega),
      e _ a (b + 1) (c - 1) ?_ ?_ ?_ (by omega), e _ (a - 1) b (c + 1) ?_ ?_ ?_ (by omega)]
    · rfl
    all_goals simp [vecHead, vecTail]
  fin_cases k
  · simpa using h0
  · have h1 := h0.rotate
    convert h1 using 1
    funext i
    fin_cases i <;> rfl
  · have h1 := h0.rotate.rotate
    convert h1 using 1
    funext i
    fin_cases i <;> rfl

/-- In one face the frames of two different sides differ by a real turn. -/
theorem exists_turn {G : F → Fin 3 → Flag ℂ m} {r : F → {a // a ∈
      (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0} → ℝ}
    (hm : 0 < m) (hgen : ∀ f, IsGenericTriple (G f)) (hr : ∀ f a, 0 < r f a)
    (hX : ∀ f a, (r f a : ℂ) = vertexCoordinate (G f) a) (f : F) {a b : Fin 3} (hab : a ≠ b) :
    ∃ N : GL (Fin m) ℝ, (IsLowerTurn (N : Matrix (Fin m) (Fin m) ℝ) ∨
        IsUpperTurn (N : Matrix (Fin m) (Fin m) ℝ)) ∧
      sideFrame T L G (f, b) * classTransport L.localSystem (T.segClass f a b) =
        complexify (N : RealPGL m) * sideFrame T L G (f, a) := by
  choose g hg using fun i => QuotientGroup.mk_surjective (G f i)
  have hpos := exists_positive_rotation (hgen f) (hr f) (hX f) g hg
  obtain ⟨N, hN, hN'⟩ : ∃ N : GL (Fin m) ℝ, (IsLowerTurn (N : Matrix (Fin m) (Fin m) ℝ) ∨
      IsUpperTurn (N : Matrix (Fin m) (Fin m) ℝ)) ∧
      projFrameOf (fun i => g (b + i)) =
        complexify (N : RealPGL m) * projFrameOf (fun i => g (a + i)) := by
    rcases (by revert hab; fin_cases a <;> fin_cases b <;> decide : b = a + 1 ∨ b = a + 1 + 1)
      with rfl | rfl
    · obtain ⟨κ, -, N, hN, h⟩ := (hpos a).exists_lowerTurn hm
      have e : rotateFrames (fun i => (g (a + i) : Matrix (Fin m) (Fin m) ℂ)) =
          fun i => (g (a + 1 + i) : Matrix (Fin m) (Fin m) ℂ) :=
        funext fun i => by rw [rotateFrames, add_assoc, add_comm 1 i]
      rw [e] at h
      obtain ⟨N', rfl, h'⟩ := exists_complexify_eq hm (hpos a).1 (hpos (a + 1)).1 h
      exact ⟨N', Or.inl hN, h'⟩
    · obtain ⟨κ, -, N, hN, h⟩ := (hpos a).exists_upperTurn hm
      have e : rotateFrames (rotateFrames fun i => (g (a + i) : Matrix (Fin m) (Fin m) ℂ)) =
          fun i => (g (a + 1 + 1 + i) : Matrix (Fin m) (Fin m) ℂ) :=
        funext fun i => by
          simp only [rotateFrames]
          rw [show a + (i + 1 + 1) = a + 1 + 1 + i by abel]
      rw [e] at h
      obtain ⟨N', rfl, h'⟩ := exists_complexify_eq hm (hpos a).1 (hpos (a + 1 + 1)).1 h
      exact ⟨N', Or.inr hN, h'⟩
  refine ⟨N, hN, ?_⟩
  have hfr : ∀ c : Fin 3, sideFrame T L G (f, c) *
      classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid c)) =
        projFrameOf (fun i => g (c + i)) := fun c => by
    have hg' : IsGenericTriple fun i => (g (c + i) : Flag ℂ m) :=
      (isGenericFrames_iff _).1 (hpos c).1
    have h1 := projFrame_smul hg'
      (classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid c))) hm
    rw [projFrame_mk _ hm (hpos c).1] at h1
    rw [← h1, sideFrame]
    congr 2
    funext i
    simp only [sideFlags, hg]
  have key : classTransport L.localSystem (T.segClass f a b) *
      classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid a)) =
        classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid b)) := by
    rw [← T.faceClass_trans f triangleCentre (triangleMid a) (triangleMid b)]
    exact (classTransport_trans _ _ _).symm
  refine mul_right_cancel (b := classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid a))) ?_
  rw [mul_assoc, key, mul_assoc, hfr a, hfr b, hN']

/-- The frames of the two sides of an edge differ by a real crossing. -/
theorem exists_crossingClass [T2Space M] {σ : E → F × Fin 3}
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {x : ChartIndex F E m → ℝ} (hx : ∀ i, 0 < x i)
    (hL : HasCoordinates T σ L fun i => (x i : ℂ)) (hm : 0 < m)
    {G : F → Fin 3 → Flag ℂ m} (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
    (hgen : ∀ f, IsGenericTriple (G f)) {q q' : F × Fin 3} (hq : T.IsMate q q') :
    ∃ C : RealPGL m, IsCrossingClass C ∧
      sideFrame T L G q' = complexify C * sideFrame T L G q := by
  have hflag : ∀ (s : F × Fin 3) i,
      IsCornerFlag T L s.1 (s.2 + i) (triangleMid s.2) (sideFlags T L G s i) := fun s i =>
    (hG s.1 (s.2 + i)).move (triangleMid s.2)
  have hgen' : ∀ s, IsGenericTriple (sideFlags T L G s) := fun s => by
    refine isGenericTriple_smul (G := fun i => G s.1 (s.2 + i)) ?_ _
    choose g hg using fun i => QuotientGroup.mk_surjective (G s.1 i)
    have h0 : IsGenericFrames fun i => (g i : Matrix (Fin m) (Fin m) ℂ) := by
      rw [isGenericFrames_iff, funext hg]
      exact hgen s.1
    have e : (fun i => G s.1 (s.2 + i)) = fun i => ((g (s.2 + i)) : Flag ℂ m) := by simp [hg]
    rw [e, ← isGenericFrames_iff]
    obtain ⟨sf, k⟩ := s
    fin_cases k
    · simpa using h0
    · convert h0.rotate using 1
      funext i
      fin_cases i <;> rfl
    · convert h0.rotate.rotate using 1
      funext i
      fin_cases i <;> rfl
  have main : ∀ (e : E) (s : F × Fin 3), T.IsMate (σ e) s → ∃ C : RealPGL m,
      IsCrossingClass C ∧ sideFrame T L G s = complexify C * sideFrame T L G (σ e) := by
    intro e s hs
    obtain ⟨-, g₀, l₀, hside, hne, Q, h0, h1, h2, h3, hval⟩ := hL.2 e
    obtain rfl : s = (g₀, l₀) := hs.unique ⟨Ne.symm hne, (hσ e).trans hside.symm⟩
    have := neBot_corner
    choose a ha using fun i => QuotientGroup.mk_surjective (sideFlags T L G (σ e) i)
    choose b hb using fun i => QuotientGroup.mk_surjective (sideFlags T L G (g₀, l₀) i)
    let t := b 2
    have e0 : sideFlags T L G (g₀, l₀) 1 = sideFlags T L G (σ e) 0 := by
      have hA := hflag (σ e) 0
      rw [add_zero] at hA
      exact (hA.eq_of_isMate hs (hflag (g₀, l₀) 1)).symm
    have e1 : sideFlags T L G (g₀, l₀) 0 = sideFlags T L G (σ e) 1 := by
      have hA := hflag (g₀, l₀) 0
      rw [add_zero] at hA
      exact hA.eq_of_isMate hs.symm (hflag (σ e) 1)
    have hs' : (fun i => ((![a 1, a 0, t] i : GL (Fin m) ℂ) : Flag ℂ m)) =
        sideFlags T L G (g₀, l₀) := by
      funext i
      fin_cases i
      · exact (ha 1).trans e1.symm
      · exact (ha 0).trans e0.symm
      · exact hb 2
    have hga : IsGenericFrames fun i => (a i : Matrix (Fin m) (Fin m) ℂ) := by
      rw [isGenericFrames_iff, funext ha]
      exact hgen' _
    have hgb : IsGenericFrames fun i => (![a 1, a 0, t] i : Matrix (Fin m) (Fin m) ℂ) := by
      rw [isGenericFrames_iff, hs']
      exact hgen' _
    have e3 : (fun i => (![a 1, a 0, t] i : Matrix (Fin m) (Fin m) ℂ)) =
        ![(a 1 : Matrix (Fin m) (Fin m) ℂ), (a 0 : Matrix (Fin m) (Fin m) ℂ),
          (t : Matrix (Fin m) (Fin m) ℂ)] := by
      funext i
      fin_cases i <;> rfl
    have hQ : Q = fun i => ((![a 0, t, a 1, a 2] i : GL (Fin m) ℂ) : Flag ℂ m) := by
      funext i
      fin_cases i
      · have hA := hflag (σ e) 0
        rw [add_zero] at hA
        exact (h0.unique hA).trans (ha 0).symm
      · exact (h1.unique (hflag (g₀, l₀) 2)).trans (hb 2).symm
      · exact (h2.unique (hflag (σ e) 1)).trans (ha 1).symm
      · exact (h3.unique (hflag (σ e) 2)).trans (ha 2).symm
    obtain ⟨κ, -, N, hN, hcr⟩ := exists_crossing (g := fun i => (a i : Matrix (Fin m) (Fin m) ℂ))
      (t := (t : Matrix (Fin m) (Fin m) ℂ)) hga (e3 ▸ hgb) hm (fun n hn0 hnm => by
        refine ⟨x (.inr (e, ⟨n, Finset.mem_Ioo.2 ⟨hn0, hnm⟩⟩)), hx _, ?_⟩
        refine Eq.trans ?_ (hval ⟨n, Finset.mem_Ioo.2 ⟨hn0, hnm⟩⟩).symm
        rw [hQ, edgeCoordinate_mk, HigherTeichmuller.edgeXRatio]
        rw [wedgeMinor_four _ _ (by simp; omega), wedgeMinor_four _ _ (by simp; omega),
          wedgeMinor_four _ _ (by simp; omega), wedgeMinor_four _ _ (by simp; omega)]
        simp [frameEdgeRatio, frameMinor, prefixCols_succ])
    rw [← e3] at hcr
    obtain ⟨C, rfl, hC⟩ := exists_complexify_eq hm hga hgb hcr
    refine ⟨_, ⟨C, rfl, hN⟩, ?_⟩
    rw [sideFrame, sideFrame, ← hs', ← funext ha, projFrame_mk _ hm hgb, projFrame_mk _ hm hga, hC]
  rcases T.side_le_two (σ (T.side q.1 q.2)) q q' (hσ _) hq.2 with h | h | h
  · have := main (T.side q.1 q.2) q'
    rw [h] at this
    exact this hq
  · exact absurd h hq.1
  · obtain ⟨C, hC, hC'⟩ := main (T.side q.1 q.2) q (by rw [h]; exact hq.symm)
    rw [h] at hC'
    refine ⟨C⁻¹, hC.inv hm, ?_⟩
    rw [hC', map_inv, inv_mul_cancel_left]

/-- **Positive framed local systems have real, faithful and discrete monodromy.** -/
theorem exists_discreteFaithful_monodromy [T2Space M] (hm : 2 ≤ m) (σ : E → F × Fin 3)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (x : ChartIndex F E m → ℝ) (hx : ∀ i, 0 < x i)
    (hL : HasCoordinates T σ L fun i => (x i : ℂ)) (x₀ : ↥((P : Set M)ᶜ)) :
    ∃ (ρ : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* RealPGL m) (c : PGL(m, ℂ)),
      (∀ γ, L.monodromy x₀ γ = c * complexify (ρ γ) * c⁻¹) ∧ IsDiscreteFaithful ρ := by
  have hm0 : 0 < m := by omega
  choose G hG hgen hX using hL.1
  -- mates
  have hmate : ∀ q : F × Fin 3, ∃ q', T.IsMate q q' := by
    intro q
    obtain ⟨-, g, l, hside, hne, -⟩ := hL.2 (T.side q.1 q.2)
    rcases T.side_le_two (σ (T.side q.1 q.2)) q (g, l) (hσ _) hside.symm with h | h | h
    · exact ⟨(g, l), fun e => hne (e ▸ h.symm), hside.symm⟩
    · exact ⟨σ (T.side q.1 q.2), fun e => hne (h.symm.trans e), (hσ _).symm⟩
    · exact absurd h.symm hne
  choose mate hmate using hmate
  choose C hC hC' using fun q => exists_crossingClass hσ hx hL hm0 hG hgen (hmate q)
  -- the letters
  have hletter : ∀ s : {s : F × Fin 3 × Fin 3 // s.2.1 ≠ s.2.2}, ∃ N : GL (Fin m) ℝ,
      IsPositiveStep (N : Matrix (Fin m) (Fin m) ℝ) ∧
        sideFrame T L G (mate (s.1.1, s.1.2.2)) *
          classTransport L.localSystem (T.segClass s.1.1 s.1.2.1 s.1.2.2) =
            complexify (N : RealPGL m) * sideFrame T L G (s.1.1, s.1.2.1) := by
    rintro ⟨⟨f, a, b⟩, hab⟩
    obtain ⟨N, hN, hN'⟩ := exists_turn (T := T) (L := L) (r := fun f a => x (.inl (f, a))) hm0 hgen
      (fun f a => hx _) hX f hab
    obtain ⟨S, hS, hS'⟩ := hC (f, b)
    have hs : ((-1 : ℝ) ^ (m - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hd : ((-1 : ℝ) ^ (m - 1) •
        ((S * N : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)).det ≠ 0 := by
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hs)
        ((Matrix.isUnit_iff_isUnit_det _).1 (S * N).isUnit).ne_zero
    refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hd, hS'.isPositiveStep_mul hN, ?_⟩
    rw [hC' (f, b), mul_assoc, hN', ← mul_assoc, ← hS, ← map_mul, ← QuotientGroup.mk_mul]
    congr 2
    exact (mk_eq_of_eq_smul hm0 (κ := (-1 : ℝ) ^ (m - 1)) rfl).symm
  choose N hN hN' using hletter
  have := T.finite_faces
  obtain ⟨c₀, hc₀, hbound⟩ := exists_ratio_bound hm N
  -- the transport along a reduced route
  have route : ∀ {y z : ↥((P : Set M)ᶜ)} {l : List (F × Fin 3 × Fin 3)}
      {φ : Path.Homotopic.Quotient y z}, T.IsRoute y z l φ → (∀ s ∈ l, s.2.1 ≠ s.2.2) →
      l ≠ [] → ∃ q q' Q s, (∀ t ∈ l.head?, IdealTriangulation.entry t = q) ∧ T.sideMid q = y ∧
        T.sideMid q' = z ∧ IsNonnegClass Q ∧
        classTransport L.localSystem φ =
          (sideFrame T L G q')⁻¹ * complexify (Q * (N s : RealPGL m)) * sideFrame T L G q := by
    intro y z l φ h
    induction h with
    | nil => exact fun _ h => absurd rfl h
    | cons f a b hl hφ ih =>
      rename_i z l φ
      intro hr _
      have hab : a ≠ b := hr (f, a, b) (List.mem_cons_self ..)
      have hstep : classTransport L.localSystem (T.segClass f a b) = (sideFrame T L G (mate (f, b)))⁻¹ *
          complexify (N ⟨(f, a, b), hab⟩ : RealPGL m) * sideFrame T L G (f, a) := by
        rw [mul_assoc, ← hN' ⟨(f, a, b), hab⟩, inv_mul_cancel_left]
      rw [classTransport_trans]
      by_cases hl0 : l = []
      · subst hl0
        obtain rfl := hφ.eq_of_nil rfl
        obtain rfl := hφ.class_of_nil
        refine ⟨(f, a), mate (f, b), 1, ⟨(f, a, b), hab⟩, by simp [IdealTriangulation.entry], rfl,
          (T.sideMid_eq (hmate (f, b)).1 (hmate (f, b)).2).symm, isNonnegClass_one, ?_⟩
        rw [classTransport_refl, one_mul, one_mul, hstep]
      · obtain ⟨q, q', Q, s, hhead, -, hq', hQ, e⟩ :=
          ih (fun t ht => hr t (List.mem_cons_of_mem _ ht)) hl0
        obtain ⟨t, l', rfl⟩ := List.exists_cons_of_ne_nil hl0
        obtain rfl : mate (f, b) = q :=
          ((hmate (f, b)).unique (hl t rfl)).trans (hhead t rfl)
        refine ⟨(f, a), q', Q * (N s : RealPGL m), ⟨(f, a, b), hab⟩,
          by simp [IdealTriangulation.entry], rfl, hq',
          hQ.mul (IsStepClass.isNonnegClass ⟨N s, rfl, hN s⟩), ?_⟩
        rw [e, hstep]
        simp only [map_mul]
        group
  -- the base point
  obtain ⟨f₀, y₀, hy₀⟩ := T.exists_faceMap_eq x₀
  let q₀ : F × Fin 3 := (f₀, 0)
  let ε : Path.Homotopic.Quotient x₀ (T.sideMid q₀) :=
    (T.faceClass f₀ y₀ (triangleMid 0)).cast hy₀.symm rfl
  let d : PGL(m, ℂ) := sideFrame T L G q₀ * classTransport L.localSystem ε
  set A := C q₀
  have hA : sideFrame T L G (mate q₀) = complexify A * sideFrame T L G q₀ := hC' q₀
  -- the possible values
  let Z : Set (RealPGL m) := coneImage hm c₀
  let Z' : Set (RealPGL m) := {z | z ∈ Z ∨ A * z ∈ Z ∨ z * A⁻¹ ∈ Z ∨ A * z * A⁻¹ ∈ Z}
  have hZ : IsClosed Z := isClosed_coneImage hm c₀
  have hZ' : IsClosed Z' := by
    refine hZ.union ((hZ.preimage (continuous_const_mul A)).union
      ((hZ.preimage (continuous_mul_const A⁻¹)).union
        (hZ.preimage ((continuous_mul_const A⁻¹).comp (continuous_const_mul A)))))
  have h1Z' : (1 : RealPGL m) ∉ Z' := by
    obtain ⟨S, hS, hS'⟩ := hC q₀
    obtain ⟨S', hS₁, hS₂⟩ := (hC q₀).inv hm0
    rintro (h | h | h | h)
    · exact one_notMem_coneImage hm hc₀ h
    · rw [mul_one, show A = (S : RealPGL m) from hS.symm] at h
      exact crossing_notMem_coneImage hm hS' h
    · rw [one_mul, show A⁻¹ = (S' : RealPGL m) from hS₁.symm] at h
      exact crossing_notMem_coneImage hm hS₂ h
    · rw [mul_one, mul_inv_cancel] at h
      exact one_notMem_coneImage hm hc₀ h
  have value : ∀ γ : FundamentalGroup ↥((P : Set M)ᶜ) x₀,
      γ = 1 ∨ ∃ z ∈ Z', d * L.monodromy x₀ γ * d⁻¹ = complexify z := by
    intro γ
    let φ : Path.Homotopic.Quotient x₀ x₀ := γ
    obtain ⟨l, hl, hr⟩ := IdealTriangulation.exists_reducedRoute
      (T := T) (s := q₀) (s₀ := q₀) (ε.symm.trans (φ.trans ε))
    by_cases hl0 : l = []
    · subst hl0
      left
      have e := hl.class_of_nil
      have h1 : φ = Path.Homotopic.Quotient.refl x₀ := by
        have h2 := congrArg (fun z => ε.trans (Path.Homotopic.Quotient.trans z ε.symm)) e
        simpa [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc ε ε.symm]
          using h2
      exact h1
    right
    obtain ⟨q, q', Q, s, -, hq, hq', hQ, e⟩ := route hl hr hl0
    have hP : Q * (N s : RealPGL m) ∈ Z := by
      obtain ⟨g, rfl, hg⟩ := hQ
      exact ⟨g * N s, mul_mem_productCone hm hg (hN s) (hbound s).1 (hbound s).2,
        QuotientGroup.mk_mul _ _ _⟩
    have ed : d * L.monodromy x₀ γ * d⁻¹ =
        sideFrame T L G q₀ * classTransport L.localSystem (ε.symm.trans (φ.trans ε)) *
          (sideFrame T L G q₀)⁻¹ := by
      have h1 : classTransport L.localSystem ε.symm = (classTransport L.localSystem ε)⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← classTransport_trans, Path.Homotopic.Quotient.symm_trans, classTransport_refl]
      have h2 : classTransport L.localSystem φ = L.monodromy x₀ γ := rfl
      rw [classTransport_trans, classTransport_trans, h1, h2]
      simp only [d]
      group
    have side : ∀ q, T.sideMid q = T.sideMid q₀ → q = q₀ ∨ q = mate q₀ := fun q hq =>
      (IdealTriangulation.eq_or_isMate_of_sideMid_eq hq.symm).imp Eq.symm
        fun h => h.unique (hmate q₀)
    rw [ed, e]
    rcases side q' hq' with rfl | rfl <;> rcases side q hq with rfl | rfl
    · exact ⟨_, Or.inl hP, by group⟩
    · refine ⟨Q * (N s : RealPGL m) * A, Or.inr (Or.inr (Or.inl ?_)), ?_⟩
      · rwa [mul_inv_cancel_right]
      · rw [hA]; simp only [map_mul]; group
    · refine ⟨A⁻¹ * (Q * (N s : RealPGL m)), Or.inr (Or.inl ?_), ?_⟩
      · rwa [mul_inv_cancel_left]
      · rw [hA]; simp only [map_mul, map_inv]; group
    · refine ⟨A⁻¹ * (Q * (N s : RealPGL m)) * A, Or.inr (Or.inr (Or.inr ?_)), ?_⟩
      · simpa [mul_assoc] using hP
      · rw [hA]; simp only [map_mul, map_inv]; group
  have hreal : ∀ γ, ∃ z, complexify z = d * L.monodromy x₀ γ * d⁻¹ := fun γ => by
    rcases value γ with rfl | ⟨z, -, hz⟩
    · exact ⟨1, by rw [map_one, map_one, mul_one, mul_inv_cancel]⟩
    · exact ⟨z, hz.symm⟩
  choose ρ hρ using hreal
  let ρ' : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* RealPGL m :=
    { toFun := ρ
      map_one' := complexify_injective (by
        rw [hρ, map_one, map_one, mul_one, mul_inv_cancel])
      map_mul' := fun γ δ => complexify_injective (by
        rw [map_mul, hρ, hρ, hρ, map_mul]
        group) }
  have mem : ∀ γ, γ ≠ 1 → ρ' γ ∈ Z' := fun γ hγ => by
    rcases value γ with h | ⟨z, hz, hz'⟩
    · exact absurd h hγ
    · rwa [show ρ' γ = z from complexify_injective ((hρ γ).trans hz')]
  refine ⟨ρ', d⁻¹, fun γ => ?_, ?_, discreteTopology_of_subset_closed _ hZ' h1Z' ?_⟩
  · show _ = d⁻¹ * complexify (ρ γ) * d⁻¹⁻¹
    rw [hρ]
    group
  · rw [injective_iff_map_eq_one]
    intro γ hγ
    by_contra h
    exact h1Z' (hγ ▸ mem γ h)
  · rintro z ⟨γ, rfl⟩ hz
    exact mem γ fun h => hz (h ▸ map_one ρ')

end FockGoncharov
