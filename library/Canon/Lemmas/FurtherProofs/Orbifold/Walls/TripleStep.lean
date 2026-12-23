/-
The equation for three successive changes in one ball.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeComplex
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Lines
import Canon.Lemmas.FurtherProofs.SingularCube.TripleTimes

/-!
# Three successive changes in one ball

Between two links of a cube three successive changes happen in one ball.  The parameters of the
equations are a plane with five faces at infinity: at two of them there is a neck at a link in
between, at two others a neck at the wall round two of the changes, and at the last one the
equations are those of a sweep.  So the numbers of solutions of any sweep are the matrix `D` in the
equation for three changes.

## Main result

* `FurtherProofs.Orbifold.CubeParts.exists_hasTripleStep`
-/

open scoped Manifold ContDiff
open Set Manifold Filter Module
open FurtherProofs.InstantonKnot (Slab basisSign basisSign_mul_self lastSign lastSign_mul_self)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism SingularCube

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c : ℝ} {L : Slab r}

/-- The face at the link between two changes. -/
private theorem HasFaces.exists_isJoinedAlong_const {S : (Fin n → Fin (m + 1)) → FloerSlice}
    {K : ∀ v, Wall F (S v).datum r} {p : ∀ ⦃v u⦄, u < v → Passage (K v) (K u)}
    {k : ∀ ⦃v w u⦄ (h : u < w) (h' : w < v), (p (h.trans h')).Neck (p h') (p h)}
    {P : ∀ ⦃v u⦄ (h : u < v), Family (p h).bundle (Times (changes v u))}
    {v w u : Fin n → Fin (m + 1)} (h₁ : u < w) (h₂ : w < v) (h : HasFaces p k L P (h₁.trans h₂))
    [Subsingleton (Times (changes v w))] [Subsingleton (Times (changes w u))] :
    ∃ a, (k h₁ h₂).IsJoinedAlong L (P (h₁.trans h₂)) (P h₂) (P h₁) (isCut_changes h₁ h₂).equiv
      fun _ => a := by
  obtain ⟨g, -, h1, -⟩ := h
  refine ⟨g w 0, ?_⟩
  rw [show (fun _ => g w 0) = g w from funext fun _ => congrArg _ (Subsingleton.elim _ _)]
  exact h1 w h₁ h₂

namespace CubeParts

variable {S : (Fin n → Fin (m + 2)) → FloerSlice} {H : Fin n × Fin m → FloerSlice}
  {K : ∀ v, Wall F (S v).datum r} {J : ∀ z, Wall F (H z).datum r} {X : CubeParts K J}
  {z z' : Fin n × Fin m} {v w w' u : Fin n → Fin (m + 2)}
  {V : ∀ z, Family (X.inside z).bundle Unit}
  {P : ∀ ⦃v u⦄ (h : u < v), Family (X.passage h).bundle (Times (changes v u))}
  {Q : ∀ ⦃z v u⦄ (hz : IsDouble z v u), Family (X.outside hz.happenBetween).bundle
    (EqualTimes (firstChange z) (secondChange z) (changes v u))}

variable (c L P) in
/-- A family between the links `v` and `u` with its faces: it is joined at the links `w` and `w'`,
and on a third face it is the family `R`. -/
private structure IsTripleFamily (h : IsTriple z z' v w w' u) (R : Family (X.passage h.lt).bundle ℝ)
    (Y : Family (X.passage h.lt).bundle (Times (changes v u)))
    (e : (ℝ × ℝ) ≃L[ℝ] Times (changes v u)) (f : ℝ → ℝ)
    (g : Times (changes v w) × Times (changes w u) → ℝ)
    (g' : Times (changes v w') × Times (changes w' u) → ℝ) (ℱ : Filter (Times (changes v u))) :
    Prop where
  isComplete : (X.passage h.lt).IsComplete Y (c + 14)
  contDiff : ContDiff ℝ ∞ f
  coincidesAt : ∀ᶠ t in atTop, ∀ l, Y.CoincidesAt (faceMap e f t l) R l
  not_sameRay ⦃w₀⦄ (h₁ : u < w₀) (h₂ : w₀ < v) :
    ¬SameRay ℝ ((isCut_changes h₁ h₂).equiv (0, 1)) (e (0, 1))
  contDiff_first : ContDiff ℝ ∞ g
  isJoinedAlong_first : (X.neck (h.lt_third.trans h.lt_second) h.lt_first).IsJoinedAlong L Y
    (P h.lt_first) (P (h.lt_third.trans h.lt_second))
    (isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).equiv g
  contDiff_last : ContDiff ℝ ∞ g'
  isJoinedAlong_last : (X.neck h.lt_third (h.lt_second.trans h.lt_first)).IsJoinedAlong L Y
    (P (h.lt_second.trans h.lt_first)) (P h.lt_third)
    (isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).equiv g'
  hasDimensionsAlong : Y.HasDimensionsAlong (X.passage h.lt).ends ℱ 2
  cocompact_le : cocompact (Times (changes v u)) ≤
    (comap (faceTime (isCut_changes (h.lt_third.trans h.lt_second) h.lt_first).equiv g) atTop ⊔
      comap (faceTime (isCut_changes h.lt_third (h.lt_second.trans h.lt_first)).equiv g') atTop) ⊔
      comap (faceTime e f) atTop ⊔ ℱ

section Triple

variable (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hc : 2 ≤ c) (hr : c + 9 ≤ r)
  (hL : c + 7 ≤ L.lower) (hL' : L.upper + (c + 7) ≤ 2 * r)
  (hV : ∀ z, (X.inside z).IsComplete (V z) c)
  (hV' : ∀ z, (V z).HasDimensionsAlong (X.inside z).ends ⊤ 1)
  (hP : ∀ ⦃v u⦄ (h : u < v), IsShort v u →
    (X.passage h).IsComplete (P h) c ∧ HasFaces X.passage X.neck L P h ∧
      ∀ z (hz : IsDouble z v u), (X.outside hz.happenBetween).IsComplete (Q hz) c ∧
        (X.pairNeck hz.happenBetween).IsJoinedAlong L (P h) (V z) (Q hz) hz.isPair.equiv fun _ => 0)
  (h : IsTriple z z' v w w' u) {R : Family (X.passage h.lt).bundle ℝ}
  (hR : WallPart.IsSweep (X.pairNeck h.happenBetween_first) (X.pairNeck h.happenBetween_last) L
    (V z) (V z') R c)
include hM hc hr hL hL' hV hV' hP hR

/-- The family between the links exists for any sweep. -/
private theorem exists_isTripleFamily : ∃ Y e f g g' ℱ, IsTripleFamily c L P h R Y e f g g' ℱ := by
  have hw := h.lt_first
  have hw' := h.lt_second
  have hu := h.lt_third
  have hvw' := hw'.trans hw
  have hwu := hu.trans hw'
  have hs₁ : IsShort v w' := ⟨_, h.isDouble_first.happenBetween.left_mem,
    h.isDouble_first.happenBetween.right_mem, h.isDouble_first.le_add_two⟩
  have hs₂ : IsShort w u := ⟨_, h.isDouble_last.happenBetween.left_mem,
    h.isDouble_last.happenBetween.right_mem, h.isDouble_last.le_add_two⟩
  have k₁ := hP hw (hs₁.left hw'.le hw.le)
  have k₂ := hP hw' (hs₂.left hu.le hw'.le)
  have k₃ := hP hu (hs₂.right hu.le hw'.le)
  have k₁₂ := hP hvw' hs₁
  have k₂₃ := hP hwu hs₂
  have := subsingleton_times h.changes_first
  have := subsingleton_times h.changes_second
  have := subsingleton_times h.changes_third
  have := subsingleton_equalTimes (firstChange_ne_secondChange z) h.changes_left
  have := subsingleton_equalTimes (firstChange_ne_secondChange z')
    (h.changes_right.trans (by rw [h.firstChange_eq]))
  let : Unique (EqualTimes (firstChange z) (secondChange z) (changes v w') ×
    Times (changes w' u)) := uniqueOfSubsingleton 0
  let : Unique (Times (changes v w) × EqualTimes (firstChange z') (secondChange z')
    (changes w u)) := uniqueOfSubsingleton 0
  obtain ⟨a, ja⟩ := HasFaces.exists_isJoinedAlong_const hw' hw k₁₂.2.1
  obtain ⟨b, jb⟩ := HasFaces.exists_isJoinedAlong_const hu hw' k₂₃.2.1
  -- the families outside of the walls round two changes
  obtain ⟨Z, hZ, hRZ⟩ := hR.exists_joins
  obtain ⟨Z', hZ', hRZ'⟩ := hR.exists_joins_neg
  have hN (z) : ∀ k, (Sum.elim (fun _ : Unit => (H z).datum) (slice (fun _ : Unit => S v)
      fun _ : Unit => S u) k).IsMorse :=
    Sum.rec (fun _ => (H z).isMorse) (Sum.rec (fun _ => (S v).isMorse) fun _ => (S u).isMorse)
  have h𝓣 (z) : ∀ k, ∃ 𝓣 : Set (SliceTerm (Sum.elim (fun _ : Unit => (H z).datum)
      (slice (fun _ : Unit => S v) fun _ : Unit => S u) k).bundle), 𝓣.Countable ∧
        SliceTerm.Detects 𝓣 :=
    Sum.rec (fun _ => (H z).exists_detects) (Sum.rec (fun _ => (S v).exists_detects)
      fun _ => (S u).exists_detects)
  obtain ⟨n₁⟩ := X.nonempty_neck_after (by linarith) hu hvw' h.happenBetween_first
    h.isDouble_first.happenBetween
  obtain ⟨n₂⟩ := X.nonempty_neck_before (by linarith) hwu hw h.happenBetween_last
    h.isDouble_last.happenBetween
  obtain ⟨R₁, hR₁, jR₁, a₁, hR₁Z⟩ := n₁.exists_isComplete_line hM (S w').isMorse (hN z) (h𝓣 z) hc
    (by linarith) (by linarith) (by linarith) (k₁₂.2.2 z h.isDouble_first).1 k₃.1 hZ b
  obtain ⟨R₂, hR₂, jR₂, a₂, hR₂Z⟩ := n₂.exists_isComplete_line hM (S w).isMorse (hN z') (h𝓣 z') hc
    (by linarith) (by linarith) (by linarith) k₁.1 (k₂₃.2.2 z' h.isDouble_last).1 hZ' a
  -- the coordinates near the faces
  obtain ⟨e, he⟩ := h.exists_equiv
  obtain ⟨g, hg, hga⟩ := (isCut_changes hwu hw).exists_faceTime_eq_left h.secondChange_ne
    h.changes_first h.changes_right a
  obtain ⟨g', hg', hgb⟩ := (isCut_changes hu hvw').exists_faceTime_eq_right
    (firstChange_ne_secondChange z) h.changes_left h.changes_third b
  obtain ⟨e₁, g₁, hg₁, he₁⟩ := exists_faceTime_eq_pairFace e
  obtain ⟨e₂, g₂, hg₂, he₂⟩ := exists_faceTime_eq_pairFace ((ContinuousLinearEquiv.prodComm ℝ ℝ
    ℝ).trans e)
  obtain ⟨e₃, g₃, hg₃, he₃', he₃⟩ := exists_faceTime_eq_constantFace e
  have hga (τ) : faceTime (isCut_changes hwu hw).equiv g τ =
      linkFace a (e.symm τ).1 (e.symm τ).2 := by rw [hga, he]
  have hgb (τ) : faceTime (isCut_changes hu hvw').equiv g' τ =
      linkFace b (e.symm τ).2 (e.symm τ).1 := by rw [hgb, he]
  let f : Bool ⊕ Bool ⊕ Unit → Times (changes v u) → ℝ :=
    Sum.elim (fun b => cond b (faceTime (isCut_changes hwu hw).equiv g)
      (faceTime (isCut_changes hu hvw').equiv g')) (Sum.elim
        (fun b => cond b (faceTime e₁ g₁) (faceTime e₂ g₂)) fun _ => faceTime e₃ g₃)
  let C : Bool ⊕ Bool ⊕ Unit → Family (X.passage h.lt).bundle (Times (changes v u)) → Prop :=
    Sum.elim (fun b Y => cond b
      ((X.neck hwu hw).IsJoinedAlong L Y (P hw) (P hwu) (isCut_changes hwu hw).equiv g)
      ((X.neck hu hvw').IsJoinedAlong L Y (P hvw') (P hu) (isCut_changes hu hvw').equiv g'))
      (Sum.elim (fun b Y => cond b
        ((X.pairNeck h.happenBetween_first).IsJoinedAlong L Y (V z) R₁ e₁ g₁)
        ((X.pairNeck h.happenBetween_last).IsJoinedAlong L Y (V z') R₂ e₂ g₂)) fun _ Y =>
          ∃ a, ∀ l, a ≤ faceTime e₃ g₃ l → Y.CoincidesAt l R (e₃.symm l).1)
  have hN₀ : ∀ k, (slice (fun _ : Unit => S v) (fun _ : Unit => S u) k).IsMorse :=
    Sum.rec (fun _ => (S v).isMorse) fun _ => (S u).isMorse
  have h1 (b) : (X.passage h.lt).HasFace (c + 7 + 5) (f b) (C b) := by
    rcases b with (_ | _) | (_ | _) | _
    · exact (X.neck hu hvw').hasFace hM (S w').isMorse hN₀ (by linarith) (by linarith) hL hL'
        (k₁₂.1.mono (by linarith)) (k₃.1.mono (by linarith)) _ hg'
    · exact (X.neck hwu hw).hasFace hM (S w).isMorse hN₀ (by linarith) (by linarith) hL hL'
        (k₁.1.mono (by linarith)) (k₂₃.1.mono (by linarith)) _ hg
    · exact (X.pairNeck h.happenBetween_last).hasFace hM (H z').isMorse hN₀ (by linarith)
        (by linarith) hL hL' ((hV z').mono (by linarith)) hR₂ e₂ hg₂
    · exact (X.pairNeck h.happenBetween_first).hasFace hM (H z).isMorse hN₀ (by linarith)
        (by linarith) hL hL' ((hV z).mono (by linarith)) hR₁ e₁ hg₁
    · exact (hR.isAlmostComplete.mono (by linarith)).hasFace hM hN₀ e₃ hg₃
  -- the corners
  set r₀ := |a| + |b| + 4 with hr₀
  have ha : |a| + 2 ≤ r₀ := by linarith [abs_nonneg b]
  have hb : |b| + 2 ≤ r₀ := by linarith [abs_nonneg a]
  have hr₀' : 4 ≤ r₀ := by linarith [abs_nonneg a, abs_nonneg b]
  have c1 {p p'} (hp : C (.inl true) p) (hp' : C (.inl false) p') : ∃ a, ∀ l,
      a ≤ f (.inl true) l → a ≤ f (.inl false) l → p.CoincidesAt l p' l :=
    WallPart.Neck.exists_coincidesAt_of_row (X.areApart_left hu hw') hp jb hp' ja (by linarith)
      (by linarith) k₂.1.isCylindricalAfter (a := r₀) fun l hl hl' =>
        h.exists_corner_links he hga hgb ha hb hl hl'
  have c2 {p p'} (hp : C (.inr (.inl true)) p) (hp' : C (.inl false) p') : ∃ a, ∀ l,
      a ≤ f (.inr (.inl true)) l → a ≤ f (.inl false) l → p.CoincidesAt l p' l :=
    WallPart.Neck.exists_coincidesAt_of_row (X.areApart_last h.isDouble_first.happenBetween) hp jR₁
      hp' (k₁₂.2.2 z h.isDouble_first).2 (by linarith) (by linarith)
      (k₁₂.2.2 z h.isDouble_first).1.isCylindricalAfter (a := r₀) fun l hl hl' =>
        h.exists_corner_first he hgb he₁ hb hl hl'
  have c3 {p p'} (hp : C (.inr (.inl false)) p) (hp' : C (.inl true) p') : ∃ a, ∀ l,
      a ≤ f (.inr (.inl false)) l → a ≤ f (.inl true) l → p.CoincidesAt l p' l :=
    WallPart.Neck.exists_coincidesAt_of_fork (X.areApart_first h.isDouble_last.happenBetween) hp jR₂
      hp' (k₂₃.2.2 z' h.isDouble_last).2 (by linarith) (by linarith)
      (k₂₃.2.2 z' h.isDouble_last).1.isCylindricalAfter (a := r₀) fun l hl hl' =>
        h.exists_corner_last he hga he₂ ha hl hl'
  have c4 {p p'} (hp : C (.inr (.inl true)) p) (hp' : C (.inr (.inr ())) p') : ∃ a, ∀ l,
      a ≤ f (.inr (.inl true)) l → a ≤ f (.inr (.inr ())) l → p.CoincidesAt l p' l :=
    WallPart.Neck.exists_coincidesAt_constant hp hp' hRZ ⟨max r₀ (2 - 4 / 3 * a₁), fun l hl => by
      have h2 := pairFace_of_constantFace (hr₀'.trans (le_max_left _ (2 - 4 / 3 * a₁)))
        (hl.trans_eq (he₃ l).2)
      exact ⟨(he₁ l).2.trans (h2.1.trans (he₃ l).1.symm), hR₁Z _ ((he₁ l).1.trans_le
        (h2.2.trans (by linarith [le_max_right r₀ (2 - 4 / 3 * a₁)])))⟩⟩
  have c5 {p p'} (hp : C (.inr (.inl false)) p) (hp' : C (.inr (.inr ())) p') : ∃ a, ∀ l,
      a ≤ f (.inr (.inl false)) l → a ≤ f (.inr (.inr ())) l → p.CoincidesAt l p' l :=
    WallPart.Neck.exists_coincidesAt_constant hp hp' hRZ' ⟨max r₀ (2 - 4 / 3 * a₂), fun l hl => by
      have h2 := pairFace_of_constantFace (hr₀'.trans (le_max_left _ (2 - 4 / 3 * a₂)))
        (hl.trans_eq ((he₃ l).2.trans (constantFace_comm _ _)))
      refine ⟨?_, hR₂Z _ ((he₂ l).1.trans_le
        (h2.2.trans (by linarith [le_max_right r₀ (2 - 4 / 3 * a₂)])))⟩
      rw [(he₃ l).1, show faceTime e₂ g₂ l = _ from (he₂ l).2.trans h2.1]
      ring⟩
  have far {f f' : Times (changes v u) → ℝ}
      {p p' : Family (X.passage h.lt).bundle (Times (changes v u))}
      (hf : ∀ l, r₀ ≤ f l → ¬r₀ ≤ f' l) :
      ∃ a, ∀ l, a ≤ f l → a ≤ f' l → p.CoincidesAt l p' l :=
    ⟨r₀, fun l hl hl' => (hf l hl hl').elim⟩
  have symm {f f' : Times (changes v u) → ℝ}
      {p p' : Family (X.passage h.lt).bundle (Times (changes v u))} :
      (∃ a, ∀ l, a ≤ f l → a ≤ f' l → p.CoincidesAt l p' l) →
        ∃ a, ∀ l, a ≤ f' l → a ≤ f l → p'.CoincidesAt l p l :=
    Exists.imp fun a ha l hl hl' => (ha l hl' hl).symm
  have n1 (l) (hl : r₀ ≤ f (.inl false) l) : ¬r₀ ≤ f (.inr (.inl false)) l := fun hl' =>
    not_le_pairFace hb (hl.trans_eq (hgb l)) (hl'.trans_eq (he₂ l).2)
  have n2 (l) (hl : r₀ ≤ f (.inl true) l) : ¬r₀ ≤ f (.inr (.inl true)) l := fun hl' =>
    not_le_pairFace ha (hl.trans_eq (hga l)) (hl'.trans_eq (he₁ l).2)
  have n3 (l) (hl : r₀ ≤ f (.inl false) l) : ¬r₀ ≤ f (.inr (.inr ())) l := fun hl' =>
    not_le_constantFace hb (hl.trans_eq (hgb l))
      (hl'.trans_eq ((he₃ l).2.trans (constantFace_comm _ _)))
  have n4 (l) (hl : r₀ ≤ f (.inl true) l) : ¬r₀ ≤ f (.inr (.inr ())) l := fun hl' =>
    not_le_constantFace ha (hl.trans_eq (hga l)) (hl'.trans_eq (he₃ l).2)
  have n5 (l) (hl : r₀ ≤ f (.inr (.inl true)) l) : ¬r₀ ≤ f (.inr (.inl false)) l := fun hl' =>
    not_le_pairFace_swap (by linarith) (hl.trans_eq (he₁ l).2) (hl'.trans_eq (he₂ l).2)
  have h2 (b b' p p') (hne : b ≠ b') (hp : C b p) (hp' : C b' p') :
      ∃ a, ∀ l, a ≤ f b l → a ≤ f b' l → p.CoincidesAt l p' l := by
    rcases b with (_ | _) | (_ | _) | _ <;> rcases b' with (_ | _) | (_ | _) | _
    exacts [(hne rfl).elim, symm (c1 hp' hp), far n1, symm (c2 hp' hp), far n3,
      c1 hp hp', (hne rfl).elim, symm (c3 hp' hp), far n2, far n4,
      symm (far n1), c3 hp hp', (hne rfl).elim, symm (far n5), c5 hp hp',
      c2 hp hp', symm (far n2), far n5, (hne rfl).elim, c4 hp hp',
      symm (far n3), symm (far n4), symm (c5 hp' hp), symm (c4 hp' hp), (hne rfl).elim]
  have h3 (b) {f'} (hf : ∀ l, f b l = f' l) : comap f' atTop ≤ ⨆ b, comap (f b) atTop :=
    funext hf ▸ le_iSup (fun b => comap (f b) atTop) b
  have h3 := (cocompact_le_comap_faces e a b).trans (sup_le (h3 (.inl true) hga)
    (sup_le (h3 (.inl false) hgb) (sup_le (h3 (.inr (.inl true)) fun l => (he₁ l).2)
      (sup_le (h3 (.inr (.inl false)) fun l => (he₂ l).2)
        (h3 (.inr (.inr ())) fun l => (he₃ l).2)))))
  obtain ⟨Y, hY, hYf⟩ := WallPart.exists_isComplete_of_hasFace hN₀
    (Sum.rec (fun _ => (S v).exists_detects) fun _ => (S u).exists_detects) (by linarith) h1 h3 h2
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) (X.passage h.lt).part
  have h4 (b) : Y.HasDimensionsAlong (X.passage h.lt).ends (comap (f (.inr (.inl b))) atTop) 2 := by
    cases b
    · exact WallPart.Neck.IsJoinedAlong.hasDimensionsAlong_comap (hYf (.inr (.inl false))) hM
        (H z').isMorse hN₀ (hN z') (by linarith) (by linarith) hL hL' hg₂ hY.isIn.toIsOver
        ((hV z').mono (by linarith)) (hV' z') hR₂
    · exact WallPart.Neck.IsJoinedAlong.hasDimensionsAlong_comap (hYf (.inr (.inl true))) hM
        (H z).isMorse hN₀ (hN z) (by linarith) (by linarith) hL hL' hg₁ hY.isIn.toIsOver
        ((hV z).mono (by linarith)) (hV' z) hR₁
  have h5 : ∀ᶠ t in atTop, ∀ l, Y.CoincidesAt (faceMap e₃ g₃ t l) R l := by
    obtain ⟨a, ha⟩ := hYf (.inr (.inr ()))
    filter_upwards [eventually_ge_atTop a] with t ht l
    have h5 := ha (faceMap e₃ g₃ t l) (ht.trans_eq (faceTime_faceMap _ _).symm)
    simpa [faceMap] using h5
  refine ⟨Y, e₃, g₃, g, g', _, hY.mono (by linarith), hg₃, h5,
    fun w₀ h₁ h₂ => he₃' ▸ h.not_sameRay he h₁ h₂, hg, hYf (.inl true), hg', hYf (.inl false),
    .iSup h4, h3.trans (le_of_eq ?_)⟩
  rw [iSup_sum, iSup_sum, iSup_bool_eq (f := fun b => comap (f (.inl b)) atTop),
    sup_comm (⨆ b, comap (f (.inr (.inl b))) atTop), ← sup_assoc, iSup_unique]
  rfl

/-- **The equation for three successive changes** in one ball.  The numbers of solutions of any
sweep between the links are the matrix `D`, up to a sign. -/
theorem exists_hasTripleStep :
    ∃ s : ℤˣ, HasTripleStep X.passage X.neck L P c fun x y => s * (X.passage h.lt).signs.number
      hR.isAlmostComplete.isIn.toIsOver univ (limits (fun _ => x) fun _ => y) := by
  classical
  obtain ⟨Y, e, f, g, g', ℱ, hY⟩ := exists_isTripleFamily hM hc hr hL hL' hV hV' hP h hR
  have hw := h.lt_first
  have hw' := h.lt_second
  have hu := h.lt_third
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) (X.passage h.lt).part
  obtain ⟨U, -, hU, hU'⟩ := hR.isAlmostComplete.isAlmostComplete.exists_isRegularOver
    (hM.hasIndexStep.openPart (X.passage h.lt).part)
    (Sum.rec (fun _ => (S v).isMorse) fun _ => (S u).isMorse)
    hR.isAlmostComplete.isIn.toIsCylindrical (X.passage h.lt).exists_time_pos isCompact_empty
  -- the link `w` or `w'`
  let link (b : Bool) : Fin n → Fin (m + 2) := cond b w w'
  have l₁ : ∀ b, u < link b := Bool.rec hu (hu.trans hw')
  have l₂ : ∀ b, link b < v := Bool.rec (hw'.trans hw) hw
  have hb : Function.Bijective fun b => (⟨link b, l₁ b, l₂ b⟩ : {w // u < w ∧ w < v}) := by
    refine ⟨?_, fun w₀ => ?_⟩
    · rintro (_ | _) (_ | _) hb
      exacts [rfl, (hw'.ne (congrArg Subtype.val hb)).elim,
        (hw'.ne' (congrArg Subtype.val hb)).elim, rfl]
    · rcases h.eq_or_eq w₀.2.1 w₀.2.2 with h7 | h7
      exacts [⟨true, Subtype.ext h7.symm⟩, ⟨false, Subtype.ext h7.symm⟩]
  have h1 : Pairwise fun b b' : Bool ⊕ Unit => ¬SameRay ℝ
      (Sum.elim (fun b => (isCut_changes (l₁ b) (l₂ b)).equiv (0, 1)) (fun _ => e (0, 1)) b)
      (Sum.elim (fun b => (isCut_changes (l₁ b) (l₂ b)).equiv (0, 1)) (fun _ => e (0, 1)) b') := by
    have h1 : changes v w ≠ changes v w' := fun h1 => firstChange_ne_secondChange z
      (Finset.mem_singleton.1 (h.changes_first ▸ h1 ▸ h.isDouble_first.secondChange_mem)).symm
    have h2 (b) := hY.not_sameRay (l₁ b) (l₂ b)
    have k₁ := isCut_changes (l₁ true) (l₂ true)
    have k₂ := isCut_changes (l₁ false) (l₂ false)
    rintro ((_ | _) | b) ((_ | _) | b') hne
    exacts [(hne rfl).elim, k₂.not_sameRay k₁ h1.symm, h2 false, k₁.not_sameRay k₂ h1,
      (hne rfl).elim, h2 true, fun h3 => h2 false h3.symm, fun h3 => h2 true h3.symm,
      (hne rfl).elim]
  have hs : -(basisSign e * (lastSign ℝ * lastSign Unit)) *
      -(basisSign e * (lastSign ℝ * lastSign Unit)) = 1 := by
    linear_combination (lastSign ℝ * lastSign Unit) ^ 2 * basisSign_mul_self e +
      lastSign Unit ^ 2 * lastSign_mul_self ℝ + lastSign_mul_self Unit
  refine ⟨⟨_, _, hs, hs⟩, (X.passage h.lt).number hY.isComplete, fun χ hχ hP₁ hP₂ x y => ?_⟩
  have h2 := Passage.eventually_sum_mul_eq hM hY.isComplete (β := Bool)
    (fun b => hχ (link b) (l₁ b) (l₂ b)) (fun b => hP₁ (link b) (l₁ b) (l₂ b))
    (fun b => hP₂ (link b) (l₁ b) (l₂ b)) (by linarith) (by linarith) (by linarith) (by linarith)
    (e := fun b => (isCut_changes (l₁ b) (l₂ b)).equiv) (g := Bool.rec g' g)
    (Bool.rec hY.contDiff_last hY.contDiff_first)
    (Bool.rec hY.isJoinedAlong_last hY.isJoinedAlong_first) (γ := Unit) (P₁ := fun _ => R)
    (fun _ => hR.isAlmostComplete.isIn.toIsOver) (U₁ := fun _ => U) (fun _ => hU) (fun _ => hU')
    (e₁ := fun _ => e) (g₁ := fun _ => f) (fun _ => hY.contDiff) (fun _ => hY.coincidesAt) h1
    hY.hasDimensionsAlong (by
      rw [iSup_bool_eq, iSup_unique]
      exact hY.cocompact_le) x y
  filter_upwards [h2] with t ht
  simp only [Finset.univ_unique, Finset.sum_singleton] at ht
  rw [← ht, neg_mul, add_neg_cancel_right, ← hb.sum_comp]
  exact Finset.sum_congr rfl fun b _ => by rw [IsCut.sign, mul_assoc]

end Triple

end CubeParts

end FurtherProofs.Orbifold
