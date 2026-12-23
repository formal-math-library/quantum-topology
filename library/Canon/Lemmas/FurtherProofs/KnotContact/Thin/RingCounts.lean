/-
The signs of the discs over thin knots on one strand.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DiscWords
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.UniformCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CommonStrands
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CutPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyDifferentials
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.HalfTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.MixedRings
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RingPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RingStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RoundStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RoundTurns

/-!
# Counts of discs over thin knots on one strand

For structures near that of the quadric each strip over a thin knot on one strand is counted once up
to sign, and each kind of half turns of a chord has the same number, up to a sign.  This sign
depends on the strands near the ends of the chord alone: two knots that agree there are compared
with a third one, which follows the first over one half of the circle and the second over the other
half.

## Main definition

* `KnotContact.Thin.HasRingCounts N J cap k H y`: the strips have the numbers `y`, and the half
  turns the numbers `H * k`.

## Main result

* `KnotContact.Thin.exists_ringCounts`: these numbers for finitely many knots.
-/

open ComplementaryLemmas (lineWord)
open Filter Set Topology
open ContactCurves.ConormalDGA (isSame_symm)

noncomputable section

namespace KnotContact

namespace Thin

variable {m : ℕ} {C a : ℝ}

/-- The half turns and the strips over the thin knot on one strand with the names `N` have the
numbers `H * k` and `y`. -/
structure HasRingCounts {K : SpaceKnot} (N : SlicedChord 1 m → ReebChord K)
    (J : Phase → Phase →L[ℝ] Phase) (cap : ReebChord K → EndOperator) (k : ℤ)
    (H : ZMod (2 * m) → ℤˣ) (y : ZMod (2 * m) → Bool → ℤˣ) : Prop where
  /-- The half turns of each of the four kinds. -/
  halfTurn : ∀ {C : ∀ c : ReebChord K, FramedCapping J c}, (∀ c, (C c).toEndOperator = cap c) →
    ∀ {ν : ℝ → Space} {hν : IsSeifertNormal K ν} {path : ∀ c : ReebChord K, FramedPath K ν c}
      (s : ZMod (2 * m)) (σ δ : ℤˣ) {x : FreeAlgebra Coefficient (ReebChord K)},
    IsSumOverClasses (fun D : ConeDisc K J => (D.positive = N (.c s 0 0) ∧ D.IsRigid) ∧
        D.IsHalfTurn σ δ) ConeDisc.IsSame
        (fun D s m => D.HasFramedSign C s ∧ D.HasFramedWeight hν path m) lineWord x →
      wordTotal [] x = H s * k
  /-- The strips to the chord at the narrow slice before and after the wide one. -/
  strip : ∀ {C : ∀ c : ReebChord K, FramedCapping J c}, (∀ c, (C c).toEndOperator = cap c) →
    ∀ {ν : ℝ → Space} {hν : IsSeifertNormal K ν} {path : ∀ c : ReebChord K, FramedPath K ν c}
      (s : ZMod (2 * m)) (v : Bool) {x : FreeAlgebra Coefficient (ReebChord K)},
    IsSumOverClasses (fun D : ConeDisc K J => D.positive = N (.e s 0 0) ∧ D.IsRigid)
        ConeDisc.IsSame (fun D s m => D.HasFramedSign C s ∧ D.HasFramedWeight hν path m)
        lineWord x →
      wordTotal [N (.c (if v then s + 1 else s) 0 0)] x = y s v

/-- The discs of each chord can be summed, and those that make half a turn, too. -/
private theorem exists_sums {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsStandardRegular K J) (hp : HasMorseLinkChords K p)
    (D : ∀ c : ReebChord K, FramedCapping J c) :
    ∃ (ν : ℝ → Space) (hν : IsSeifertNormal K ν) (path : ∀ c : ReebChord K, FramedPath K ν c)
      (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K))
      (part : ReebChord K → ℤˣ → ℤˣ → FreeAlgebra Coefficient (ReebChord K)),
      (∀ c, IsSumOverClasses (fun E : ConeDisc K J => E.positive = c ∧ E.IsRigid)
        ConeDisc.IsSame (fun E s m => E.HasFramedSign D s ∧ E.HasFramedWeight hν path m)
        lineWord (d c)) ∧
      ∀ c σ δ, IsSumOverClasses (fun E : ConeDisc K J => (E.positive = c ∧ E.IsRigid) ∧
          E.IsHalfTurn σ δ) ConeDisc.IsSame
        (fun E s m => E.HasFramedSign D s ∧ E.HasFramedWeight hν path m) lineWord
        (part c σ δ) := by
  obtain ⟨ν, hν⟩ := exists_isSeifertNormal K
  obtain ⟨R, hR⟩ := hν.exists_isTorusFrame
  choose d hd using exists_isSumOverClasses hJ hp ⟨ν, hν, R, hR, hp.notMem⟩
    (fun c => (hR.nonempty_framedPath hν c).some) D
  have hpart (c) (σ δ : ℤˣ) := (hd c).exists_add (fun E => E.IsHalfTurn σ δ) fun E E' h =>
    ⟨.of_isSame h, .of_isSame (isSame_symm h)⟩
  choose part _ _ hpart _ using hpart
  exact ⟨ν, hν, _, d, part, hd, hpart⟩

/-- In the differential of the round knot with the names `N` the strips are units, and the half
turns of each chord cancel at nontrivial signs and have the total number `k`, up to sign. -/
private def IsRoundWith {K : SpaceKnot} (N : SlicedChord 1 m → ReebChord K)
    (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)) (k : ℕ) : Prop :=
  (∀ s (v : Bool), IsUnit (wordTotal [N (.c (if v then s + 1 else s) 0 0)] (d (N (.e s 0 0))))) ∧
    ∀ s, (wordTotal [] (d (N (.c s 0 0)))).natAbs = k ∧ ∀ u v : ℤˣ, u = -1 ∨ v = -1 →
      signMap u v (wordCoeff [] (d (N (.c s 0 0)))) = 0

/-- **The discs over the round thin knot.** -/
private theorem eventually_isRoundWith (ha : 3 ≤ a) : ∀ᶠ m : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {K : SpaceKnot} {N : SlicedChord 1 m → ReebChord K},
      IsRingKnot m a ε (fun _ => 1) (fun _ => 0) N →
      ∀ {J : ℕ → Phase → Phase →L[ℝ] Phase}, StructureTendsto 3 J modelStructure →
      ∀ {d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)},
      (∀ l, IsFramedDifferential K (J l) (d l)) → ∀ᶠ l in atTop, ∃ k, IsRoundWith N (d l) k := by
  filter_upwards [eventually_signMap_eq_zero (a := a) (by linarith), eventually_isUnit_strip ha,
    IsRing.eventually_strips (C := 1) (by linarith), eventually_gt_atTop 0] with m hzero hunit
    hstrips hm
  filter_upwards [hzero, hunit, hstrips (isRing_one le_rfl)] with ε hzero hunit hstrips K N hN J hJ
    d hd
  replace hzero := hzero hN hJ hd
  filter_upwards [hzero, hunit hN hJ hd (hzero.mono fun l hl s => hl s _ _ (.inl rfl)),
    hstrips hN hJ hd] with l hzero hunit hstrips
  refine ⟨(wordTotal [] (d l (N (.c 0 0 0)))).natAbs, hunit, fun s => ⟨?_, hzero s⟩⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective s
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    have h1 := Int.natAbs_eq_natAbs_iff.2 (.inr (eq_neg_of_add_eq_zero_left (hstrips n)))
    have h2 := Int.isUnit_iff_natAbs_eq.1 (hunit n false)
    have h3 := Int.isUnit_iff_natAbs_eq.1 (hunit n true)
    simp only [Bool.false_eq_true, if_true, if_false] at h2 h3
    rw [Int.natAbs_mul, Int.natAbs_mul, h2, h3, one_mul, one_mul] at h1
    rw [Nat.cast_succ, ← h1, ih]

/-- **The discs over one thin knot on one strand**, from those over the round one. -/
private theorem eventually_hasRingCounts (hC : 1 ≤ C) (ha : 1 + 2 * C ≤ a) : ∀ᶠ m : ℕ in atTop,
    ∀ {f g : ℝ → ℝ}, IsRing C f g → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {K K₀ : SpaceKnot}
      {N : SlicedChord 1 m → ReebChord K} {N₀ : SlicedChord 1 m → ReebChord K₀},
      IsRingKnot m a ε f g N → IsRingKnot m a ε (fun _ => 1) (fun _ => 0) N₀ →
      ∀ {p : Space}, HasMorseLinkChords K p →
      ∀ {cap : ReebChord K → EndOperator} {J : ℕ → Phase → Phase →L[ℝ] Phase},
      StructureTendsto 3 J modelStructure → (∀ l, IsStandardRegular K (J l) ∧
        ∀ c : ReebChord K, ∃ C : FramedCapping (J l) c, C.toEndOperator = cap c) →
      ∀ {d₀ : ℕ → ReebChord K₀ → FreeAlgebra Coefficient (ReebChord K₀)},
      (∀ l, IsFramedDifferential K₀ (J l) (d₀ l)) → ∀ᶠ l in atTop, ∀ k, IsRoundWith N₀ (d₀ l) k →
        ∃ (H : ZMod (2 * m) → ℤˣ) (y : ZMod (2 * m) → Bool → ℤˣ),
          HasRingCounts N (J l) cap (k / 4 : ℕ) H y ∧
          (((k / 4 : ℕ) : ℤ) ≠ 0 → ∀ s, (y s false * H s : ℤ) + y s true * H (s + 1) = 0) := by
  filter_upwards [IsRing.eventually_associated ha, IsRing.eventually_halfTurn ha,
    IsRing.eventually_strips ha] with m hassoc hhalf hstrips f g h
  filter_upwards [hassoc h (isRing_one hC), hhalf h, hstrips h] with ε hassoc hhalf hstrips K K₀ N
    N₀ hN hN₀ p hp cap J hJ hreg d₀ hd₀
  choose D hD using fun l => (hreg l).2
  choose ν hν path d part hd hpart using fun l => exists_sums (hreg l).1 hp (D l)
  have hofficial (l) : IsFramedDifferential K (J l) (d l) :=
    ⟨(hreg l).1, ν l, hν l, D l, path l, hd l⟩
  filter_upwards [hassoc hN hN₀ hJ hJ hofficial hd₀, hhalf hN hJ fun l => (hreg l).1,
    hstrips hN hJ hofficial] with l hassoc hhalf hstrips k ⟨hunit, hk⟩
  have hconst (s : ZMod (2 * m)) := hassoc (.c s 0 0) [] (Nat.zero_le 1) fun _ => rfl
  choose z hz hz' using fun s => hhalf (hν l) (path l) (D l) s _ (part l (N (.c s 0 0)))
    (hd l _) (hpart l _) fun u v h =>
      ((hconst s).map (signMap u v)).eq_zero_iff.2 ((hk s).2 u v h)
  have hsign (s) : ∃ H : ℤˣ, z s = H * (k / 4 : ℕ) := by
    have h1 := (Int.natAbs_eq_iff_associated.2 ((hconst s).map total)).trans (hk s).1
    change (wordTotal [] (d l (N (.c s 0 0)))).natAbs = k at h1
    rw [hz] at h1
    obtain h2 | h2 := (z s).natAbs_eq
    · exact ⟨1, by push_cast; omega⟩
    · exact ⟨-1, by push_cast; omega⟩
  choose H hH using hsign
  have hy (s : ZMod (2 * m)) (v : Bool) : IsUnit (wordTotal
      [N (.c (if v then s + 1 else s) 0 0)] (d l (N (.e s 0 0)))) :=
    ((hassoc (.e s 0 0) [.c (if v then s + 1 else s) 0 0] le_rfl (by simp)).map total).symm.isUnit
      (hunit s v)
  choose y hy using hy
  have hcap {D' : ∀ c : ReebChord K, FramedCapping (J l) c}
      (hD' : ∀ c, (D' c).toEndOperator = cap c) : D' = D l := funext fun c =>
    FramedCapping.toEndOperator_injective ((hD' c).trans (hD l c).symm)
  refine ⟨H, y, ⟨fun hD' ν' hν' path' s σ δ x hx => ?_, fun hD' ν' hν' path' s v x hx => ?_⟩,
    fun hk0 s => ?_⟩
  · obtain rfl := hcap hD'
    exact (wordTotal_eq_of_forall_iff (fun _ _ => .rfl) hx (hpart l _ σ δ)).trans
      ((hz' s σ δ).trans (hH s))
  · obtain rfl := hcap hD'
    exact (wordTotal_eq_of_forall_iff (fun _ _ => .rfl) hx (hd l _)).trans (hy s v).symm
  · have h1 := hstrips s
    have h2 := hy s false
    have h3 := hy s true
    simp only [Bool.false_eq_true, if_true, if_false] at h2 h3
    rw [hz, hz, hH, hH, ← h2, ← h3] at h1
    exact (mul_eq_zero.1 (by linear_combination h1 : (y s false * H s + y s true * H (s + 1) : ℤ) *
      (4 * (k / 4 : ℕ)) = 0)).resolve_right (by omega)

/-- Finitely many strands, the round one, and those that follow two of them over half of the circle
each. -/
private theorem exists_rings (hC : 1 ≤ C) {ι : Type} [Finite ι] {f g : ι → ℝ → ℝ}
    (h : ∀ i, IsRing C (f i) (g i)) {S : Type} [Finite S] (t : S → ℝ) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ Real.pi / 2) :
    ∃ (κ : Type) (_ : Finite κ) (F G : κ → ℝ → ℝ) (e : ι → κ) (o : κ), (∀ k, IsRing C (F k) (G k)) ∧
      (∀ i, F (e i) = f i ∧ G (e i) = g i) ∧ (F o = (fun _ => 1) ∧ G o = fun _ => 0) ∧
      ∀ i i' s, (∀ θ, |θ - t s| < η ∨ |θ - (t s + Real.pi)| < η → f i θ = f i' θ ∧ g i θ = g i' θ) →
        ∃ k, ∀ σ : ℤˣ, ∀ b ∈ Ioo (-η) (Real.pi + η),
          F k (t s + Real.pi + σ * b) = F (e (if σ = 1 then i' else i)) (t s + Real.pi + σ * b) ∧
            G k (t s + Real.pi + σ * b) =
              G (e (if σ = 1 then i' else i)) (t s + Real.pi + σ * b) := by
  have key (x : ι × ι × S) : ∃ F G : ℝ → ℝ, IsRing C F G ∧
      ((∀ θ, |θ - t x.2.2| < η ∨ |θ - (t x.2.2 + Real.pi)| < η →
          f x.1 θ = f x.2.1 θ ∧ g x.1 θ = g x.2.1 θ) →
        (∀ θ ∈ Ioo (t x.2.2 - η) (t x.2.2 + Real.pi + η), F θ = f x.1 θ ∧ G θ = g x.1 θ) ∧
          ∀ θ ∈ Ioo (t x.2.2 + Real.pi - η) (t x.2.2 + 2 * Real.pi + η),
            F θ = f x.2.1 θ ∧ G θ = g x.2.1 θ) := by
    by_cases hx : ∀ θ, |θ - t x.2.2| < η ∨ |θ - (t x.2.2 + Real.pi)| < η →
      f x.1 θ = f x.2.1 θ ∧ g x.1 θ = g x.2.1 θ
    · obtain ⟨F, G, h1, h2⟩ := (h x.1).exists_mixed (h x.2.1) hη hη' hx
      exact ⟨F, G, h1, fun _ => h2⟩
    · exact ⟨_, _, h x.1, fun h1 => absurd h1 hx⟩
  choose F G hFG hmix using key
  refine ⟨Option (ι ⊕ ι × ι × S), inferInstance, fun k => k.elim (fun _ => 1) (Sum.elim f F),
    fun k => k.elim (fun _ => 0) (Sum.elim g G), fun i => some (.inl i), none, ?_,
    fun i => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun i i' s h1 => ⟨some (.inr (i, i', s)), fun σ b hb => ?_⟩⟩
  · rintro (_ | i | x)
    exacts [isRing_one hC, h i, hFG x]
  · obtain ⟨h2, h3⟩ := hmix (i, i', s) h1
    obtain rfl | rfl := Int.units_eq_one_or σ
    · exact h3 _ ⟨by push_cast; linarith [hb.1], by push_cast; linarith [hb.2]⟩
    · exact h2 _ ⟨by push_cast; linarith [hb.2], by push_cast; linarith [hb.1]⟩

/-- Strands that agree over half of the circle pass through the same points there. -/
private theorem point_eq_of_mem {f g f' g' : ℝ → ℝ} {θ ε : ℝ} {σ : ℤˣ} (hm : 0 < m)
    (h : ∀ b ∈ Ioo (-(4 * Real.pi / m)) (Real.pi + 4 * Real.pi / m),
      f (θ + σ * b) = f' (θ + σ * b) ∧ g (θ + σ * b) = g' (θ + σ * b)) {b : ℝ}
    (hb : b ∈ Ioo (-(7 * (Real.pi / (2 * m)))) (Real.pi + 7 * (Real.pi / (2 * m)))) :
    point (ripple m a (a ^ 2) fun _ : Fin 1 => f) (ripple m a 0 fun _ => g) ε 0 (θ + σ * b) =
      point (ripple m a (a ^ 2) fun _ : Fin 1 => f') (ripple m a 0 fun _ => g') ε 0
        (θ + σ * b) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨x, hx⟩ : ∃ x, x = Real.sin (4 * m * (θ + σ * b)) / (4 * m) := ⟨_, rfl⟩
  have h1 : |x| ≤ Real.pi / (2 * m) := by
    rw [hx, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * m)]
    exact div_le_div₀ Real.pi_pos.le ((Real.abs_sin_le_one _).trans (by linarith [Real.two_le_pi]))
      (by positivity) (by linarith)
  have h2 : 4 * Real.pi / m = 8 * (Real.pi / (2 * m)) := by ring
  have h3 : θ + σ * b - x = θ + σ * (b - σ * x) := by
    obtain rfl | rfl := Int.units_eq_one_or σ <;> push_cast <;> ring
  have h4 := h (b - σ * x) <| by
    rw [abs_le] at h1
    obtain rfl | rfl := Int.units_eq_one_or σ <;> push_cast <;> constructor <;>
      linarith [hb.1, hb.2]
  rw [← h3] at h4
  simp only [point, ripple, ← hx, h4]

/-- The ends of a chord at a narrow slice, over half of the circle. -/
private theorem IsRingKnot.ends {f g : ℝ → ℝ} {ε : ℝ} {K : SpaceKnot}
    {N : SlicedChord 1 m → ReebChord K} (h : IsRingKnot m a ε f g N)
    (hs : IsSliced m 1 (ripple m a (a ^ 2) fun _ : Fin 1 => f) (ripple m a 0 fun _ => g))
    (hm : 0 < m) (s : ZMod (2 * m)) (σ : ℤˣ) :
    (N (.c s 0 0)).finish.1 = point (ripple m a (a ^ 2) fun _ : Fin 1 => f)
        (ripple m a 0 fun _ => g) ε 0 (narrowAngle s + Real.pi) ∧
      (N (.c s 0 0)).start.1 = point (ripple m a (a ^ 2) fun _ : Fin 1 => f)
        (ripple m a 0 fun _ => g) ε 0 (narrowAngle s + Real.pi + σ * Real.pi) := by
  obtain ⟨q, hq⟩ := (SlicedChord.finishAt_angle hm (fun _ => (1 : Equiv.Perm (Fin 1)))
    (.c s 0 0)).2 trivial
  have h1 : narrowAngle s + Real.pi + σ * Real.pi =
      narrowAngle s + (if σ = 1 then 1 else 0 : ℤ) * (2 * Real.pi) := by
    obtain rfl | rfl := Int.units_eq_one_or σ
    · norm_num
      ring
    · norm_num
  rw [h.isNaming.finish, h.isNaming.start, sub_eq_iff_eq_add'.1 hq, h1, point_add hs.toIsConfLoop,
    point_add hs.toIsConfLoop]
  exact ⟨congrArg (point _ _ _ · _) (Subsingleton.elim _ _),
    congrArg (point _ _ _ · _) (Subsingleton.elim _ _)⟩

/-- **The signs of the discs over thin knots on one strand.**  The numbers of half turns over all of
them are equal up to signs, and these signs depend on the ends of the chords alone. -/
theorem exists_ringCounts (hC : 1 ≤ C) (ha : 1 + 2 * C ≤ a) : ∀ᶠ m : ℕ in atTop,
    ∀ {ι : Type} [Finite ι] {f g : ι → ℝ → ℝ}, (∀ i, IsRing C (f i) (g i)) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (κ : Type) (_ : Finite κ) (K : κ → SpaceKnot) (p : κ → Space) (e : ι → κ)
      (N : ∀ i, SlicedChord 1 m → ReebChord (K (e i))),
      (∀ k, HasMorseLinkChords (K k) (p k) ∧
        HasSimpleLines (unitConormal (K k) ∪ unitFibre (p k)) ∧ (∀ s, ‖K k 0 s‖ < 3) ∧ ‖p k‖ < 3) ∧
      (∀ i, IsRingKnot m a ε (f i) (g i) (N i)) ∧
      ∀ {cap : ∀ K : SpaceKnot, ReebChord K → EndOperator}, IsUniformCapping cap modelStructure →
      ∀ {J : ℕ → Phase → Phase →L[ℝ] Phase}, StructureTendsto 3 J modelStructure →
      (∀ l k, IsStandardRegular (K k) (J l) ∧
        ∀ c : ReebChord (K k), ∃ C : FramedCapping (J l) c, C.toEndOperator = cap _ c) →
      ∀ᶠ l in atTop, ∃ (k : ℤ) (H : ι → ZMod (2 * m) → ℤˣ) (y : ι → ZMod (2 * m) → Bool → ℤˣ),
        (∀ i, HasRingCounts (N i) (J l) (cap _) k (H i) (y i)) ∧
        (k ≠ 0 → (∀ i s, (y i s false * H i s : ℤ) + y i s true * H i (s + 1) = 0) ∧
          ∀ i i' s, (∀ θ : ℝ, |θ - narrowAngle s| < 4 * Real.pi / m ∨
            |θ - (narrowAngle s + Real.pi)| < 4 * Real.pi / m →
              f i θ = f i' θ ∧ g i θ = g i' θ) → H i s = H i' s) := by
  filter_upwards [eventually_isSliced_of_isRing ha, eventually_ge_atTop 24,
    eventually_hasRingCounts hC ha, eventually_isRoundWith (a := a) (by linarith)]
    with m hsl hm hcounts hround ι _ f g h
  have hm0 : (24 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 0 < m := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  have hpi := Real.pi_pos
  obtain ⟨κ, _, F, G, e, o, hFG, he, ho, hmix⟩ := exists_rings hC h (narrowAngle (m := m))
    (η := 4 * Real.pi / m) (by positivity) <| by
      rw [div_le_div_iff₀ (by linarith) two_pos]
      nlinarith
  have hρ (i j : Fin 1) : (1 : Equiv.Perm (Fin 1)).SameCycle i j := Subsingleton.elim i j ▸ .rfl
  filter_upwards [eventually_all.2 fun k => eventually_exists_isRingKnot hm1 (hsl (hFG k)),
    eventually_all.2 fun k => hcounts (hFG k), hround,
    eventually_all.2 fun k => eventually_all.2 fun k' => IsSliced.eventually_wordTotal_halfTurns_eq
      hm (hsl (hFG k)) hρ (hsl (hFG k')) hρ] with ε hknot hcounts hround hagree
  choose K N p hK hp hl hR hR' using hknot
  refine ⟨κ, inferInstance, K, p, e, fun i => N (e i), fun k => ⟨hp k, hl k, fun s =>
    (hR k s).trans (by norm_num), (hR' k).trans (by norm_num)⟩, fun i => ?_, ?_⟩
  · rw [← (he i).1, ← (he i).2]
    exact hK (e i)
  intro cap hcap J hJ hreg
  choose D hD using fun l k => (hreg l k).2
  choose ν hν path d part hd hpart using fun l k => exists_sums (hreg l k).1 (hp k) (D l k)
  have hKo : IsRingKnot m a ε (fun _ => 1) (fun _ => 0) (N o) := by
    rw [← ho.1, ← ho.2]
    exact hK o
  have hdo (l) : IsFramedDifferential (K o) (J l) (d l o) :=
    ⟨(hreg l o).1, ν l o, hν l o, D l o, path l o, hd l o⟩
  filter_upwards [eventually_all.2 fun k => hcounts k (hK k) hKo (hp k) hJ (hreg · k) hdo,
    hround hKo hJ hdo,
    eventually_all.2 fun k => eventually_all.2 fun k' => hagree k k' (hK k).isKnot (hK k').isKnot
      hcap hJ fun l => (hreg l k).1.admissible.1] with l hcounts ⟨z, hz⟩ hagree
  choose H y hH hy using fun k => hcounts k z hz
  refine ⟨(z / 4 : ℕ), fun i => H (e i), fun i => y (e i), fun i => hH (e i), fun hz0 =>
    ⟨fun i => hy (e i) hz0, fun i i' s hs => ?_⟩⟩
  obtain ⟨k, hk⟩ := hmix i i' s hs
  have hends (k) := (hK k).ends (hsl (hFG k)) hm1 s
  have key (σ : ℤˣ) : H k s = H (e (if σ = 1 then i' else i)) s := by
    have h1 {b : ℝ} := point_eq_of_mem (a := a) (ε := ε) (b := b) hm1 (hk σ)
    have hw : 0 < 7 * (Real.pi / (2 * m)) := by positivity
    have h2 := hagree k (e (if σ = 1 then i' else i)) (hD l _) (hD l _) (δ := 1) (fun b => h1)
      (hends k σ).1 (hends k σ).2 (by
        rw [(hends _ σ).1, (hends _ σ).1]
        simpa using (h1 (b := 0) ⟨by linarith, by linarith⟩).symm)
      (by rw [(hends _ σ).2, (hends _ σ).2, h1 ⟨by linarith, by linarith⟩])
      (hpart l k _ _ _) (hpart l _ _ _ _)
    rw [(hH _).halfTurn (hD l _) _ _ _ (hpart l _ _ _ _),
      (hH _).halfTurn (hD l _) _ _ _ (hpart l _ _ _ _)] at h2
    exact Units.ext (mul_right_cancel₀ hz0 h2)
  simpa using (key (-1)).symm.trans (key 1)

end Thin

end KnotContact

end
