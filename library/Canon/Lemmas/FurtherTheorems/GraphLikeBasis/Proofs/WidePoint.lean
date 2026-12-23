/-
Two banded points on one arc as one banded point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CableSlide
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollarMove
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkPoints
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CarriedStrands
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.WideInterval

/-!
# Two banded points as one

A slide along an arc which contains two banded points of colours `a` and `b` carries the strands of
one point of colour `a + b` to theirs.  So the classes of 3-manifolds with tangles are the same for
the two points and for the one.  Its turnbacks between the first `a` strands or between the last `b`
strands are those of the two points.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.fusedPoints`: the banded points without one, another one recoloured.
* `FurtherTheorems.GraphLikeBasis.IsWideEquiv`: classes for one point read as classes for two.

## Main statements

* `FurtherTheorems.GraphLikeBasis.exists_fusedPoints`: the number of points drops by one.
* `FurtherTheorems.GraphLikeBasis.IsWideInterval.isStrandMap`: the strands correspond.
* `FurtherTheorems.GraphLikeBasis.IsWideInterval.hasTurnback_carry_iff`: so do the turnbacks.
* `FurtherTheorems.GraphLikeBasis.IsWideInterval.exists_isWideEquiv`: so do the classes.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold FurtherNotions.PointAction Set Skein WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface}

/-- The banded points of `P` with the numbers `e l`, the point `j` coloured by `m`. -/
abbrev fusedPoints (P : BandedPoints S) {n : ℕ} (e : Fin n ↪ Fin P.count) (j : Fin n) (m : ℕ) :
    BandedPoints S :=
  subPoints P e (update (fun l => P.colour (e l)) j m)

/-- Two banded points become one: the numbers of the points and their colours. -/
theorem exists_fusedPoints (P : BandedPoints S) {i₁ i₂ : Fin P.count} (h : i₁ ≠ i₂) :
    ∃ (n : ℕ) (e : Fin n ↪ Fin P.count) (j : Fin n), n < P.count ∧ e j = i₁ ∧
      (∀ i, i ∈ range e ↔ i ≠ i₂) ∧ ∀ c, (∀ l, (fusedPoints P e j c).colour l = c ∨
        ∃ i, (fusedPoints P e j c).colour l = P.colour i) ∧
        ∑ l, (fusedPoints P e j c).colour l + P.colour i₁ + P.colour i₂ = ∑ i, P.colour i + c := by
  classical
  let s := Finset.univ.erase i₂
  let e : Fin s.card ↪ Fin P.count := (s.orderEmbOfFin rfl).toEmbedding
  have he : range e = s := s.range_orderEmbOfFin rfl
  obtain ⟨j, hj⟩ : i₁ ∈ range e := by simp [he, s, h]
  refine ⟨s.card, e, j, ?_, hj, fun i => by simp [he, s], fun c => ⟨fun (l : Fin s.card) => ?_, ?_⟩⟩
  · exact (Finset.card_erase_lt_of_mem (Finset.mem_univ i₂)).trans_eq (Finset.card_fin _)
  · by_cases hl : l = j
    · subst hl
      exact .inl (update_self l c fun l => P.colour (e l))
    · exact .inr ⟨e l, update_of_ne hl c fun l => P.colour (e l)⟩
  · have h₁ := Finset.sum_update_of_mem (Finset.mem_univ j) (fun l => P.colour (e l)) c
    have h₂ := Finset.add_sum_erase Finset.univ P.colour (Finset.mem_univ i₂)
    have h₃ := Finset.add_sum_erase Finset.univ (fun l => P.colour (e l)) (Finset.mem_univ j)
    have h₄ : ∑ l, P.colour (e l) = ∑ i ∈ s, P.colour i := by
      rw [← Finset.sum_map Finset.univ e P.colour]
      exact Finset.sum_congr (Finset.coe_injective (by simp [he])) fun _ _ => rfl
    rw [Finset.sdiff_singleton_eq_erase] at h₁
    show ∑ l, update (fun l => P.colour (e l)) j c l + _ + _ = _
    rw [h₁, ← h₂, ← h₄, ← h₃, hj]
    ring

/-- A piece of an interval that is an affine piece of an arc. -/
theorem image_affine {I γ : ℝ → S.surface.carrier} {c : ℝ}
    (hI : ∀ t ∈ Icc (-1 : ℝ) 1, I t = γ ((t + c) / 4)) {u v : ℝ} (hu : -1 ≤ u) (hv : v ≤ 1) :
    I '' Icc u v = γ '' Icc ((u + c) / 4) ((v + c) / 4) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(t + c) / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      (hI t ⟨hu.trans ht.1, ht.2.trans hv⟩).symm⟩
  · rintro ⟨s, hs, rfl⟩
    have h1 : 4 * s - c ∈ Icc u v := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨_, h1, (hI _ ⟨hu.trans h1.1, h1.2.trans hv⟩).trans (congrArg γ (by ring))⟩

variable {P : BandedPoints S} {i₁ i₂ : Fin P.count} {γ : ℝ → S.surface.carrier} {n N : ℕ}
  {e : Fin n ↪ Fin P.count} {j : Fin n}

/-- The equivalence `χ` reads the classes of 3-manifolds with tangles for one banded point as those
for the two points `i₁` and `i₂` on the arc `γ`, slid along it by `φ`. -/
structure IsWideEquiv (i₁ i₂ : Fin P.count) (γ : ℝ → S.surface.carrier) (φ : ℝ → ℝ) {p : ℕ}
    {A : ℂˣ} (χ : RawSpace p A (fusedPoints P e j N) ≃ₗ[ℂ] RawSpace p A P) : Prop where
  /-- A turnback between strands of one of the two bundles gives the vector zero. -/
  toState_eq_zero : ∀ (F : PointFilling (fusedPoints P e j N)) (l : Fin n)
    (k k' : Fin ((fusedPoints P e j N).colour l)), (k : ℕ) + 1 = k' →
    (l = j → (k' : ℕ) ≠ P.colour i₁) → F.TurnsBackAt l k k' → toState p A P (χ (rawMk p A F)) = 0
  /-- Every turnback comes from one between strands of one of the two bundles. -/
  exists_turnback : ∀ G : PointFilling P, G.HasTurnback →
    ∃ (F : PointFilling (fusedPoints P e j N)) (l : Fin n)
      (k k' : Fin ((fusedPoints P e j N).colour l)), (k : ℕ) + 1 = k' ∧
      (l = j → (k' : ℕ) ≠ P.colour i₁) ∧ F.TurnsBackAt l k k' ∧ χ (rawMk p A F) = rawMk p A G
  /-- Every class for the two points comes from the same 3-manifold. -/
  exists_rawMk : ∀ G : PointFilling P, ∃ F : PointFilling (fusedPoints P e j N),
    (ConnectedSpace G.2.1.toBordismB.carrier → ConnectedSpace F.2.1.toBordismB.carrier) ∧
      χ (rawMk p A F) = rawMk p A G
  /-- The vector is that of the same 3-manifold with the tangle slid along the arc, as near to the
  boundary as desired. -/
  exists_slide : ∀ (F : PointFilling (fusedPoints P e j N)) {ε : ℝ}, 0 < ε → ∃ (θ : ℝ → ℝ)
    (Φ : F.2.1.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ F.2.1.toBordismB.carrier),
    Continuous θ ∧ (∀ r ≤ ε / 2, θ r = 1) ∧ (∀ r, ε ≤ r → θ r = 0) ∧
    (∀ (q : EuclideanHalfSpace 1), ∀ t ∈ Icc (-1 : ℝ) 1, Φ (F.2.1.toBordismB.outCollar (q, γ t)) =
      F.2.1.toBordismB.outCollar (q, γ (SlideAlongArc.slide φ (θ (halfLineCoord q)) t))) ∧
    (∀ (q : EuclideanHalfSpace 1) (i : Fin P.count), i ≠ i₁ → i ≠ i₂ → ∀ t ∈ Icc (-1 : ℝ) 1,
      Φ (F.2.1.toBordismB.outCollar (q, P.interval i t)) =
        F.2.1.toBordismB.outCollar (q, P.interval i t)) ∧
    (∀ w, w ∉ F.2.1.toBordismB.outCollar '' {q | halfLineCoord q.1 < ε} → Φ w = w) ∧
    (∀ K, IsCollaredFraming (fusedPoints P e j N) F.2.1.toBordismB.outCollar F.2.2.1 K →
      IsCollaredFraming P F.2.1.toBordismB.outCollar (Φ '' F.2.2.1) (Φ '' K)) ∧
    ∃ hT : P.IsTangle F.2.1.toBordismB.outCollar (Φ '' F.2.2.1),
      toState p A P (χ (rawMk p A F)) = PointStateSpace.mk p A ⟨F.1, F.2.1, Φ '' F.2.2.1, hT⟩

variable (h : IsWideInterval P i₁ i₂ γ) (hj : e j = i₁)
  (he : ∀ i, i ∈ range e ↔ i ≠ i₂) (hN : N = P.colour i₁ + P.colour i₂)
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} {φ : ℝ → ℝ}
  (hφ : IsCableSlide (P.colour i₁) (P.colour i₂) φ)
  (hfγ : ∀ t ∈ Icc (-1 : ℝ) 1, f (γ t) = γ (φ t))
  (hfo : ∀ i, i ≠ i₁ → i ≠ i₂ → ∀ t ∈ Icc (-1 : ℝ) 1, f (P.interval i t) = P.interval i t)
include h hj he hN hφ hfγ hfo

/-- **A slide makes the strands of two banded points from those of one.** -/
theorem IsWideInterval.isStrandMap : (fusedPoints P e j N).IsStrandMap P f := by
  subst hN
  have hl : ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i₁ (cableStrand (P.colour i₁) k t) =
      f (P.interval i₁ (cableStrand (P.colour i₁ + P.colour i₂) (k.castAdd _) t)) :=
    fun k t ht => by
      have h1 := cableStrand_mem_Icc k ht
      have h2 := cableStrand_mem_Icc (k.castAdd (P.colour i₂)) ht
      rw [h.left _ h1, h.left _ h2, hfγ _ ⟨by linarith [h2.1], by linarith [h2.2]⟩, hφ.left k t ht]
  have hr : ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i₂ (cableStrand (P.colour i₂) k t) =
      f (P.interval i₁ (cableStrand (P.colour i₁ + P.colour i₂) (k.natAdd _) t)) :=
    fun k t ht => by
      have h1 := cableStrand_mem_Icc k ht
      have h2 := cableStrand_mem_Icc (k.natAdd (P.colour i₁)) ht
      rw [h.right _ h1, h.left _ h2, hfγ _ ⟨by linarith [h2.1], by linarith [h2.2]⟩,
        hφ.right k t ht]
  have hcj : update (fun l => P.colour (e l)) j (P.colour i₁ + P.colour i₂) j =
    P.colour i₁ + P.colour i₂ := update_self _ _ _
  have hcl : ∀ l, l ≠ j → update (fun l => P.colour (e l)) j (P.colour i₁ + P.colour i₂) l =
    P.colour (e l) := fun l hl => update_of_ne hl _ _
  have hij : (fusedPoints P e j (P.colour i₁ + P.colour i₂)).interval j = P.interval i₁ :=
    congrArg P.interval hj
  have hne : ∀ l, l ≠ j → e l ≠ i₁ ∧ e l ≠ i₂ := fun l hl =>
    ⟨fun e' => hl (e.injective (e'.trans hj.symm)), (he _).1 ⟨l, rfl⟩⟩
  refine .of_intervals (fun (l : Fin n) N hN k => ?_) (fun i N hN k => ?_)
  · rcases eq_or_ne l j with hlj | hlj
    · subst l
      obtain rfl := hcj.symm.trans hN
      induction k using Fin.addCases with
      | left k => exact ⟨i₁, _, rfl, k, fun t ht => hij ▸ hl k t ht⟩
      | right k => exact ⟨i₂, _, rfl, k, fun t ht => hij ▸ hr k t ht⟩
    · exact ⟨e l, N, (hcl l hlj).symm.trans hN, k, fun t ht =>
        (hfo _ (hne l hlj).1 (hne l hlj).2 _ (cableStrand_mem_Icc k ht)).symm⟩
  · rcases eq_or_ne i i₁ with rfl | hi₁
    · subst hN
      exact ⟨j, _, hcj, k.castAdd _, fun t ht => hij ▸ (hl k t ht).symm⟩
    rcases eq_or_ne i i₂ with rfl | hi₂
    · subst hN
      exact ⟨j, _, hcj, k.natAdd _, fun t ht => hij ▸ (hr k t ht).symm⟩
    obtain ⟨l, rfl⟩ := (he i).2 hi₂
    exact ⟨l, N, (hcl l fun e' => hi₁ (e' ▸ hj)).trans hN, k, fun t ht =>
      hfo _ hi₁ hi₂ _ (cableStrand_mem_Icc k ht)⟩

/-- **The turnbacks at two banded points** are those of the one point between strands of one of the
two bundles. -/
theorem IsWideInterval.hasTurnback_carry_iff
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (F : PointFilling (fusedPoints P e j N)) :
    (F.carry hf (h.isStrandMap hj he hN hφ hfγ hfo)).HasTurnback ↔
      ∃ (l : Fin n) (k k' : Fin ((fusedPoints P e j N).colour l)),
        (k : ℕ) + 1 = k' ∧ (l = j → (k' : ℕ) ≠ P.colour i₁) ∧ F.TurnsBackAt l k k' := by
  have hQ := h.isStrandMap hj he hN hφ hfγ hfo
  have hcj : (fusedPoints P e j N).colour j = P.colour i₁ + P.colour i₂ := by
    show update (fun l => P.colour (e l)) j N j = _
    rw [update_self, hN]
  have hcl : ∀ l : Fin n, l ≠ j → (fusedPoints P e j N).colour l = P.colour (e l) :=
    fun l hl => update_of_ne hl N fun l => P.colour (e l)
  have hij : (fusedPoints P e j N).interval j = P.interval i₁ := congrArg P.interval hj
  have hle : ∀ {N : ℕ} {k k' : Fin N}, k ≤ k' → cableStrand N k (-1) ≤ cableStrand N k' 1 :=
    fun {N k k'} hk => by
      have h1 : (0 : ℝ) < N := Nat.cast_pos.2 k.pos
      have h2 : ((k : ℕ) : ℝ) ≤ (k' : ℕ) := by exact_mod_cast hk
      simp only [cableStrand, cableCentre]
      gcongr
      norm_num
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h1' : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm := (strictMono_of_deriv_pos hφ.deriv_pos).monotone
  have hpiece : ∀ {u v : ℝ}, -1 ≤ u → u ≤ v → v ≤ 1 →
      f '' (γ '' Icc u v) = γ '' Icc (φ u) (φ v) := fun {u v} hu huv hv => by
    rw [← show φ '' Icc u v = Icc (φ u) (φ v) from
      Subset.antisymm (image_subset_iff.2 fun _ ht => ⟨hm ht.1, hm ht.2⟩)
        (intermediate_value_Icc huv hφ.contDiff.continuous.continuousOn), image_image, image_image]
    exact image_congr fun t ht => hfγ t ⟨hu.trans ht.1, ht.2.trans hv⟩
  have hleft : ∀ {u v : ℝ}, -1 ≤ u → v ≤ 1 →
      P.interval i₁ '' Icc u v = γ '' Icc ((u - 2) / 4) ((v - 2) / 4) :=
    image_affine (c := -2) h.left
  have T1 : ∀ (k k' : Fin ((fusedPoints P e j N).colour j)) (m m' : Fin (P.colour i₁)),
      (k : ℕ) = m → (k' : ℕ) = m' → m ≤ m' →
      ((F.carry hf hQ).TurnsBackAt i₁ m m' ↔ F.TurnsBackAt j k k') :=
    fun k k' m m' hk hk' hm => F.turnsBackAt_carry_iff hf hQ (by
      have e₁ := cableStrand_congr hcj (k' := m.castAdd (P.colour i₂)) hk (-1)
      have e₂ := cableStrand_congr hcj (k' := m'.castAdd (P.colour i₂)) hk' 1
      have b₁ := cableStrand_mem_Icc (m.castAdd (P.colour i₂)) h1'
      have b₂ := cableStrand_mem_Icc (m'.castAdd (P.colour i₂)) h1
      rw [hij, e₁, e₂, hleft b₁.1 b₂.2, hpiece (by linarith [b₁.1])
        (by linarith [hle (show m.castAdd (P.colour i₂) ≤ m'.castAdd _ from hm)])
        (by linarith [b₂.2]), hφ.left m _ h1', hφ.left m' _ h1,
        hleft (cableStrand_mem_Icc m h1').1 (cableStrand_mem_Icc m' h1).2])
  have T2 : ∀ (k k' : Fin ((fusedPoints P e j N).colour j)) (m m' : Fin (P.colour i₂)),
      (k : ℕ) = P.colour i₁ + m → (k' : ℕ) = P.colour i₁ + m' → m ≤ m' →
      ((F.carry hf hQ).TurnsBackAt i₂ m m' ↔ F.TurnsBackAt j k k') :=
    fun k k' m m' hk hk' hm => F.turnsBackAt_carry_iff hf hQ (by
      have e₁ := cableStrand_congr hcj (k' := m.natAdd (P.colour i₁)) hk (-1)
      have e₂ := cableStrand_congr hcj (k' := m'.natAdd (P.colour i₁)) hk' 1
      have b₁ := cableStrand_mem_Icc (m.natAdd (P.colour i₁)) h1'
      have b₂ := cableStrand_mem_Icc (m'.natAdd (P.colour i₁)) h1
      rw [hij, e₁, e₂, hleft b₁.1 b₂.2, hpiece (by linarith [b₁.1])
        (by linarith [hle (show m.natAdd (P.colour i₁) ≤ m'.natAdd _ from
          Fin.le_def.2 (Nat.add_le_add_left hm _))])
        (by linarith [b₂.2]), hφ.right m _ h1', hφ.right m' _ h1,
        image_affine h.right (cableStrand_mem_Icc m h1').1 (cableStrand_mem_Icc m' h1).2])
  have T3 : ∀ (l : Fin n), l ≠ j → ∀ (k k' : Fin ((fusedPoints P e j N).colour l))
      (m m' : Fin (P.colour (e l))), (k : ℕ) = m → (k' : ℕ) = m' →
      ((F.carry hf hQ).TurnsBackAt (e l) m m' ↔ F.TurnsBackAt l k k') :=
    fun l hl k k' m m' hk hk' => F.turnsBackAt_carry_iff hf hQ (by
      rw [cableStrand_congr (hcl l hl) hk, cableStrand_congr (hcl l hl) hk', image_image]
      exact image_congr fun t ht => hfo _ (fun e' => hl (e.injective (e'.trans hj.symm)))
        ((he _).1 ⟨l, rfl⟩) t ⟨(cableStrand_mem_Icc m h1').1.trans ht.1,
          ht.2.trans (cableStrand_mem_Icc m' h1).2⟩)
  constructor
  · rintro ⟨i, m, m', δ, hm, hδ, hR⟩
    have hT : (F.carry hf hQ).TurnsBackAt i m m' := ⟨δ, hδ, hR⟩
    have hmm : m ≤ m' := Fin.le_def.2 (by omega)
    by_cases hi₁ : i = i₁
    · subst hi₁
      exact ⟨j, ⟨m, by omega⟩, ⟨m', by omega⟩, hm, fun _ => m'.2.ne,
        (T1 ⟨m, by omega⟩ ⟨m', by omega⟩ m m' rfl rfl hmm).1 hT⟩
    by_cases hi₂ : i = i₂
    · subst hi₂
      exact ⟨j, ⟨P.colour i₁ + m, by omega⟩, ⟨P.colour i₁ + m', by omega⟩, by simp only; omega,
        fun _ => by simp only; omega,
        (T2 ⟨P.colour i₁ + m, by omega⟩ ⟨P.colour i₁ + m', by omega⟩ m m' rfl rfl hmm).1 hT⟩
    obtain ⟨l, rfl⟩ := (he i).2 hi₂
    have hl : l ≠ j := fun e' => hi₁ (e' ▸ hj)
    have := hcl l hl
    exact ⟨l, ⟨m, by omega⟩, ⟨m', by omega⟩, hm, fun e' => (hl e').elim,
      (T3 l hl ⟨m, by omega⟩ ⟨m', by omega⟩ m m' rfl rfl).1 hT⟩
  · rintro ⟨l, k, k', hk, hkj, hT⟩
    suffices H : ∃ (i : Fin P.count) (m m' : Fin (P.colour i)), (m : ℕ) + 1 = m' ∧
        (F.carry hf hQ).TurnsBackAt i m m' by
      obtain ⟨i, m, m', hm, δ, hδ, hR⟩ := H
      exact ⟨i, m, m', δ, hm, hδ, hR⟩
    by_cases hl : l = j
    · subst hl
      have := k'.2
      rcases lt_or_ge (k' : ℕ) (P.colour i₁) with hlt | hge
      · exact ⟨i₁, ⟨k, by omega⟩, ⟨k', hlt⟩, hk,
          (T1 k k' ⟨k, by omega⟩ ⟨k', hlt⟩ rfl rfl (Fin.le_def.2 (by simp only; omega))).2 hT⟩
      · have hne := hkj rfl
        exact ⟨i₂, ⟨k - P.colour i₁, by omega⟩, ⟨k' - P.colour i₁, by omega⟩, by simp only; omega,
          (T2 k k' ⟨k - P.colour i₁, by omega⟩ ⟨k' - P.colour i₁, by omega⟩ (by simp only; omega)
            (by simp only; omega) (Fin.le_def.2 (by simp only; omega))).2 hT⟩
    · have h2 := hcl l hl
      exact ⟨e l, ⟨k, by omega⟩, ⟨k', by omega⟩, hk,
        (T3 l hl k k' ⟨k, by omega⟩ ⟨k', by omega⟩ rfl rfl).2 hT⟩

omit hfγ hfo in
/-- **Two banded points as one**: the classes of the 3-manifolds with tangles correspond. -/
theorem IsWideInterval.exists_isWideEquiv {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ χ : RawSpace p A (fusedPoints P e j N) ≃ₗ[ℂ] RawSpace p A P,
      IsWideEquiv i₁ i₂ γ φ χ := by
  obtain ⟨D, hD, hD0, hDγ, hDo⟩ := h.exists_slide hφ.contDiff hφ.deriv_pos
    (hφ.eq_self _ (by norm_num)) hφ.eq_one
  have hDp : ∀ s, S.surface.orientation.Preserves S.surface.orientation (D s) :=
    S.surface.orientation.preserves_of_diffeomorph_family D hD (Diffeomorph.ext hD0)
  have hγ : ∀ t ∈ Icc (-1 : ℝ) 1, D 1 (γ t) = γ (φ t) := fun t ht => by
    rw [hDγ 1 t ht, Real.smoothTransition.one, SlideAlongArc.slide_one]
  have ho := fun i h₁ h₂ => hDo i h₁ h₂ 1
  have hst := h.isStrandMap hj he hN hφ hγ ho
  have hh : (⟨D 1, (D 1).continuous⟩ : C(S.surface.carrier, S.surface.carrier)).Homotopic
      (.id _) := by
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun q => D q.1 q.2, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
    · exact hD.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · exact hD0 x
    · rfl
  obtain ⟨χ, hχ⟩ := exists_carryEquiv (hDp 1) hst hp hA
  have htb := h.hasTurnback_carry_iff hj he hN hφ hγ ho (hDp 1)
  refine ⟨χ, fun F l k k' hk hl hF => ?_, fun G hG => ?_, fun G => ⟨G.uncarry (hDp 1) hst, id,
    (hχ _).trans (congrArg _ (G.carry_uncarry (hDp 1) hst))⟩, fun F ε hε => ?_⟩
  · rw [hχ]
    exact PointStateSpace.mk_eq_zero_of_hasTurnback ((htb F).2 ⟨l, k, k', hk, hl, hF⟩)
  · obtain ⟨l, k, k', hk, hl, hF⟩ := (htb (G.uncarry (hDp 1) hst)).1
      ((G.carry_uncarry (hDp 1) hst).symm ▸ hG)
    exact ⟨_, l, k, k', hk, hl, hF, (hχ _).trans (congrArg _ (G.carry_uncarry (hDp 1) hst))⟩
  · let θ : ℝ → ℝ := fun r => Real.smoothTransition (2 - 2 * r / ε)
    have h0 : ∀ r, ε ≤ r → θ r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, le_div_iff₀ hε]
      linarith)
    have h1 : ∀ r ≤ ε / 2, θ r = 1 := fun r hr => Real.smoothTransition.one_of_one_le (by
      rw [le_sub_comm, div_le_iff₀ hε]
      linarith)
    obtain ⟨Φ, hΦ, hΦD, hΦo⟩ := exists_collarMove F.2.1.toBordismB hD hD0 (θ := θ)
      (Real.smoothTransition.contDiff.comp (by fun_prop)) h0
    have hΦf : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < ε / 2 →
        Φ (F.2.1.toBordismB.outCollar q) = F.2.1.toBordismB.outCollar (q.1, D 1 q.2) :=
      fun q hq => (hΦD q).trans (by rw [h1 _ hq.le])
    refine ⟨fun r => Real.smoothTransition (θ r), Φ, ?_, fun r hr => by simp [h1 r hr],
      fun r hr => by simp [h0 r hr], fun q t ht => (hΦD _).trans (by rw [hDγ _ t ht]),
      fun q i h₁ h₂ t ht => (hΦD _).trans (by rw [hDo i h₁ h₂ _ t ht]), hΦo, fun K hK => ?_, ?_⟩
    · exact Real.smoothTransition.continuous.comp (Real.smoothTransition.continuous.comp
        (by fun_prop))
    · exact hK.image_diffeomorph hst Φ (half_pos hε) hΦf
    · obtain ⟨hT, hF⟩ := (hasUniqueValues hp hA).mk_carry (hDp 1) hh hst F hΦ (half_pos hε) hΦf
      exact ⟨hT, (congrArg (toState p A P) (hχ F)).trans hF⟩

end FurtherTheorems.GraphLikeBasis
