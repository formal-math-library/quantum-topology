/-
Finitely many rigid discs of a kind in a setting of compactness.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.OtherDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ClassLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Finiteness
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Counted
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearMoved
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Unique

/-!
# Finitely many rigid discs

The discs of a kind that are discs of a setting of compactness have limits.  When the limits of
rigid discs do not break, and rigid discs are isolated up to the symmetries, there are finitely many
with one chord at infinity.

## Main results

* `KnotContact.Compactness.StarLimit.eventually_isMoved`: discs that tend to an isolated disc.
* `KnotContact.DiscKind.IsRealised.exists_finset`: finitely many discs.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing

/-- Lists of which one is a monotone rearrangement of the other are equal. -/
theorem sigma_eq_of_strictMono {k m : ℕ} {f : Fin k → Fin m} (hf : StrictMono f)
    (hf' : Function.Surjective f) {α : Type*} {e : Fin k → α} {c : Fin m → α}
    (h : ∀ j, c (f j) = e j) : (⟨m, c⟩ : Σ k, Fin k → α) = ⟨k, e⟩ := by
  obtain rfl : k = m := by
    simpa using Fintype.card_of_bijective ⟨hf.injective, hf'⟩
  obtain rfl : f = id := (hf.range_inj strictMono_id).1 (by simp [hf'.range_eq])
  rw [← funext h]
  rfl

/-- Infinitely many lists of a sequence agree, if the actions of their members have a bound
together. -/
theorem exists_frequently_eq_list {ι Y : Type*} [Finite ι] {action : ι → ℝ} {y : Y → ι}
    (hy : Function.Injective y) (hpos : ∀ b, 0 < action (y b)) {A : ℝ} (l : ℕ → Σ k, Fin k → Y)
    (hl : ∀ n, ∑ i, action (y ((l n).2 i)) ≤ A) :
    ∃ (k : ℕ) (e : Fin k → Y), ∃ᶠ n in atTop, l n = ⟨k, e⟩ := by
  have := Finite.of_injective y hy
  obtain ⟨M, hM⟩ := exists_card_le_of_action action A
  have hM' n : (l n).1 < M + 1 := Nat.lt_succ_of_le (hM _ _ (fun i => hpos _) (hl n))
  obtain ⟨⟨k, e⟩, hk⟩ := Finite.exists_infinite_fiber
    fun n => (⟨⟨(l n).1, hM' n⟩, (l n).2⟩ : Σ k : Fin (M + 1), Fin k → Y)
  refine ⟨k, e, (Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hk)).mono fun n hn => ?_⟩
  exact congrArg (fun t : Σ k : Fin (M + 1), Fin k → Y => (⟨t.1, t.2⟩ : Σ k, Fin k → Y)) hn

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {X Y : Type} {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι}

/-- **Discs that tend to an isolated disc**, and do not break, are moved copies of it in the end. -/
theorem Compactness.StarLimit.eventually_isMoved {k : ℕ} {b : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase}
    {c : ι} {e : Fin k → ι} (s : StarLimit 𝒯 L R V (fun _ => T) b u c e) (h : IsSetting 𝒯 L R V)
    (hT : T ∈ 𝒯) (hs : s.broken = ∅) {G : Subgroup ℝˣ} (hG : T.HasScalings G) {q : ℝ} (hq : 0 < q)
    (hsT : s.target.IsSame (T.scale q)) (hb : ∀ n, StrictMono (b n))
    (hu : ∀ n, IsEndDisc T L R V (b n) c e (u n)) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {v : HalfMap} (hv : ∀ z : ℍ, v z = scaleFibre q (s.map z))
    (hiso : ∀ᶠ w in 𝓝[cylinderMaps T L R V c e] v, HalfMap.IsMoved G v w) :
    ∀ᶠ n in atTop, HalfMap.IsMoved G v (U (s.index n)) := by
  have hmoved := HalfMap.isMoved_equivalence G
  have hi i : i ∉ s.broken := by simp [hs]
  obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hiso
  obtain ⟨ε, hε, hnear⟩ := exists_forall_isNearMap hO
  obtain ⟨g, hg, hg'⟩ := hG.exists_tendsto (fun n => (s.pos n).2) s.tendsto_target hq hsT
    (one_mem _)
  filter_upwards [s.eventually_isNearMap_move hU (D := v) (g := 1) (by simp) hq.ne'
    (by simpa using hv) (f := fun n => g n) (by simpa using hg') (E := fun _ => v) (h := fun _ => 1)
    (r' := fun _ => 1) (fun i h => absurd h (hi i)) (f' := 0) (fun i h => absurd h (hi i)) hε]
    with n ⟨l, hl, hlv, _⟩
  obtain ⟨hs0, hsT⟩ := hG.isSame_scale (hg n)
  exact hmoved.trans (hO' ⟨hnear _ hlv, move_mem_cylinderMaps h hT hl hs0 hsT
    ⟨_, _, hb _, hu _, hU _⟩⟩) (hmoved.symm ⟨l, g n, hg n, rfl⟩)

/-- **Rigid discs are finitely many** up to the symmetries, when their limits do not break and they
are isolated. -/
theorem DiscKind.IsRealised.exists_finset (h𝒟 : 𝒟.IsRealised id T L R V F κ x y)
    (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {degX : X → ℤ} {deg : Y → ℤ} {r : ℤ}
    (hr : ∀ D, 𝒟.IsRigid D ↔ degX (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + r)
    (hlim : ∀ (a : X) (k : ℕ) (e : Fin k → Y) (b : ℕ → Fin k → ℝ) (u : ℕ → ℂ → Phase),
      degX a = ∑ i, deg (e i) + r → (∀ n, StrictMono (b n)) →
        (∀ n, IsEndDisc T L R V (b n) (x a) (fun i => y (e i)) (u n)) →
          ∃ s : StarLimit 𝒯 L R V (fun _ => T) b u (x a) fun i => y (e i),
            s.broken = ∅ ∧ ∃ q : ℝ, 0 < q ∧ s.target.IsSame (T.scale q))
    (hiso : ∀ D, 𝒟.IsRigid D →
      ∀ᶠ v in 𝓝[cylinderMaps T L R V (x (𝒟.top D)) fun i => y (𝒟.chord D i)] 𝒟.map D,
        HalfMap.IsMoved 𝒟.scalings (𝒟.map D) v) (a : X) :
    ∃ s : Finset 𝒟.Disc, ∀ D, 𝒟.IsRigid D → 𝒟.top D = a → ∃ E ∈ s, 𝒟.IsSame E D := by
  refine 𝒟.exists_finset_of_seq fun D hD => ?_
  have hmoved := HalfMap.isMoved_equivalence 𝒟.scalings
  have := h.finite
  -- a subsequence with one list of letters
  obtain ⟨k, e, he⟩ := exists_frequently_eq_list h𝒟.injective.2 h𝒟.action_pos.2
    (A := V.action (x a)) (fun n => ⟨_, 𝒟.chord (D n)⟩) fun n => by
      obtain ⟨-, u, -, hu, -⟩ := h𝒟.exists_isEndDisc (D n)
      rw [← (hD n).2]
      exact hu.sum_action_le h hT
  obtain ⟨φ, hφ, he⟩ := extraction_of_frequently_atTop he
  have hu n : ∃ (b : Fin k → ℝ) (u : ℂ → Phase), StrictMono b ∧
      (∀ z : ℍ, 𝒟.map (D (φ n)) z = u z) ∧ IsEndDisc T L R V b (x a) (fun i => y (e i)) u := by
    obtain ⟨hb, u, hu, hu', -⟩ := h𝒟.exists_isEndDisc (D (φ n))
    rw [(hD _).2] at hu'
    have key {k' : ℕ} {b' : Fin k' → ℝ} {e' : Fin k' → Y} (hb' : StrictMono b')
        (hu' : IsEndDisc T L R V b' (x a) (fun i => y (e' i)) u)
        (h1 : (⟨k', e'⟩ : Σ k, Fin k → Y) = ⟨k, e⟩) : ∃ b : Fin k → ℝ, StrictMono b ∧
          IsEndDisc T L R V b (x a) (fun i => y (e i)) u := by
      cases h1
      exact ⟨b', hb', hu'⟩
    obtain ⟨b, h1, h2⟩ := key hb hu' (he n)
    exact ⟨b, u, h1, hu, h2⟩
  choose b u hb hu hdisc using hu
  have hsum {k' : ℕ} {e' : Fin k' → Y} (h1 : (⟨k', e'⟩ : Σ k, Fin k → Y) = ⟨k, e⟩) :
      ∑ i, deg (e' i) = ∑ i, deg (e i) := by
    cases h1
    rfl
  have hdeg : degX a = ∑ i, deg (e i) + r := by
    rw [← hsum (he 0), ← (hr _).1 (hD _).1, (hD _).2]
  -- the limit disc
  obtain ⟨s, hs, q, hq, hsT⟩ := hlim a k e b u hdeg hb hdisc
  have hi i : i ∉ s.broken := by simp [hs]
  choose f hf hf' using fun i => s.tendstoStar.existsUnique i (hi i)
  have hchord j : s.chord j = y (e (f j)) := by
    have := s.chord_source (f j) (hi _)
    rwa [hf] at this
  have hlist : (⟨s.arity, fun i => e (f i)⟩ : Σ k, Fin k → Y) = ⟨k, e⟩ :=
    sigma_eq_of_strictMono (s.monotone_source.strictMono_of_injective fun i j hij =>
      (hf' _ i hij).trans (hf' _ j rfl).symm) (fun i => ⟨f i, hf i⟩) fun j => by
        rw [← hf' _ j rfl]
  have hw := s.isEndDisc
  rw [funext hchord] at hw
  obtain ⟨E, rfl, hE, hEz⟩ := h𝒟.exists_disc_of_isSame h s.mem_target hq hsT s.strictMono_point hw
  have hlist' : (⟨𝒟.arity E, 𝒟.chord E⟩ : Σ k, Fin k → Y) = ⟨k, e⟩ :=
    (congrArg (fun t : Σ k, (Fin k → ℝ) × (Fin k → Y) => (⟨t.1, t.2.2⟩ : Σ k, Fin k → Y)) hE).trans
      hlist
  have hiso' {k' : ℕ} {e' : Fin k' → Y} (h1 : (⟨k', e'⟩ : Σ k, Fin k → Y) = ⟨k, e⟩)
      (h2 : ∀ᶠ v in 𝓝[cylinderMaps T L R V (x (𝒟.top E)) fun i => y (e' i)] 𝒟.map E,
        HalfMap.IsMoved 𝒟.scalings (𝒟.map E) v) :
      ∀ᶠ v in 𝓝[cylinderMaps T L R V (x (𝒟.top E)) fun i => y (e i)] 𝒟.map E,
        HalfMap.IsMoved 𝒟.scalings (𝒟.map E) v := by
    cases h1
    exact h2
  -- the discs of the subsequence are moved copies of it
  obtain ⟨n, hn⟩ := eventually_atTop.1 <| s.eventually_isMoved h hT hs h𝒟.hasScalings hq hsT hb
    hdisc hu hEz (hiso' hlist' (hiso E ((hr E).2 (by rw [hdeg, hsum hlist']))))
  exact ⟨_, _, hφ (s.strictMono_index n.lt_succ_self),
    hmoved.trans (hmoved.symm (hn n le_rfl)) (hn (n + 1) n.le_succ)⟩

end KnotContact

end
