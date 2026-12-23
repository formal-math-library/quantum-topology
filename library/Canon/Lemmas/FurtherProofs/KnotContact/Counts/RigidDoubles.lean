/-
Finitely many rigid discs with two positive punctures in a setting of compactness.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RigidDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleLimit
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleScaled

/-!
# Finitely many rigid discs with two positive punctures

When the limits of rigid discs with two positive punctures do not break, and such discs are isolated
up to the symmetries, there are finitely many with two given positive chords.

## Main results

* `KnotContact.Compactness.StarLimit.exists_isDoubleDisc_of_broken`: limits that do not break.
* `KnotContact.DiscKind.IsRealisedDouble.exists_finset`: finitely many discs.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord}

/-- **The limit of discs with two positive punctures**, if it does not break, is such a disc with
the same ends. -/
theorem Compactness.StarLimit.exists_isDoubleDisc_of_broken (h : IsSetting 𝒯 L R V)
    (hp : ∀ i, (V.map i 1).1 = p → (V.map i (-1)).1 ≠ p) {k : ℕ} {T : ℕ → Target}
    {b : ℕ → Fin k → ℝ} {b' : ℕ → ℝ} {u : ℕ → ℂ → Phase} {c f : ι} {e : Fin k → ι}
    (hu : ∀ n, IsDoubleDisc K p (T n) L R V (b n) (b' n) c e f (u n))
    (s : StarLimit 𝒯 L R V T (fun n => Fin.snoc (b n) (b' n)) u c (Fin.snoc e f))
    (hs : s.broken = ∅) :
    ∃ (q : Fin k → ℝ) (q' : ℝ), IsDoubleDisc K p s.target L R V q q' c e f s.map := by
  have hi i : i ∉ s.broken := by simp [hs]
  obtain ⟨N, τ, hτ, hw⟩ := s.exists_isDoubleDisc h hp hu (hi _)
  have h1 : StrictMono s.source := s.monotone_source.strictMono_of_injective fun i j hij => by
    obtain ⟨l, -, hl⟩ := s.tendstoStar.existsUnique (s.source i) (hi _)
    rw [hl i rfl, hl j hij.symm]
  let σ : Fin (k + 1) ≃o Fin s.arity := h1.orderIsoOfSurjective _ fun i =>
    (s.tendstoStar.existsUnique i (hi i)).exists
  obtain rfl : N = k := by simpa using Fintype.card_congr (τ.trans σ.symm).toEquiv
  obtain rfl : τ = σ := Subsingleton.elim _ _
  have h2 (i : Fin N) : s.chord (σ i.castSucc) = e i :=
    (s.chord_source i.castSucc (hi _)).trans (Fin.snoc_castSucc (α := fun _ => ι) _ _ _)
  rw [funext h2] at hw
  exact ⟨_, _, hw⟩

/-- **Rigid discs with two positive punctures are finitely many** up to the symmetries, when their
limits do not break and they are isolated. -/
theorem DiscKind.IsRealisedDouble.exists_finset {X Y : Type} {𝒟 : DiscKind (X × X) Y}
    {second : 𝒟.Disc → ℝ} {flip : ι → ι} {x : X → ι} {y : Y → ι}
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hp : ∀ i, (V.map i 1).1 = p → (V.map i (-1)).1 ≠ p)
    {degX : X × X → ℤ} {deg : Y → ℤ} {r : ℤ}
    (hr : ∀ D, 𝒟.IsRigid D ↔ degX (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + r)
    (hlim : ∀ (a : X × X) (k : ℕ) (e : Fin k → Y) (b : ℕ → Fin k → ℝ) (b' : ℕ → ℝ)
      (u : ℕ → ℂ → Phase), degX a = ∑ i, deg (e i) + r →
        (∀ n, IsDoubleDisc K p T L R V (b n) (b' n) (x a.1) (fun i => y (e i)) (flip (x a.2))
          (u n)) →
          ∃ s : StarLimit 𝒯 L R V (fun _ => T) (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ))
            u (x a.1) (Fin.snoc (fun i => y (e i)) (flip (x a.2))),
            s.broken = ∅ ∧ ∃ q : ℝ, 0 < q ∧ s.target.IsSame (T.scale q))
    (hiso : ∀ D, 𝒟.IsRigid D →
      ∀ᶠ v in 𝓝[cylinderMaps T L R V (x (𝒟.top D).1) (Fin.snoc (fun i => y (𝒟.chord D i))
        (flip (x (𝒟.top D).2)) : Fin (𝒟.arity D + 1) → ι)] 𝒟.map D,
          HalfMap.IsMoved 𝒟.scalings (𝒟.map D) v) (a : X × X) :
    ∃ s : Finset 𝒟.Disc, ∀ D, 𝒟.IsRigid D → 𝒟.top D = a → ∃ E ∈ s, 𝒟.IsSame E D := by
  refine 𝒟.exists_finset_of_seq fun D hD => ?_
  have hmoved := HalfMap.isMoved_equivalence 𝒟.scalings
  have := h.finite
  have hdisc n : ∃ u : ℂ → Phase, (∀ z : ℍ, 𝒟.map (D n) z = u z) ∧
      IsDoubleDisc K p T L R V (𝒟.puncture (D n)) (second (D n)) (x a.1)
        (fun i => y (𝒟.chord (D n) i)) (flip (x a.2)) u := by
    obtain ⟨u, hu, hu', -⟩ := h𝒟.exists_isDoubleDisc (D n)
    exact ⟨u, hu, (hD n).2 ▸ hu'⟩
  -- a subsequence with one list of letters
  obtain ⟨k, e, he⟩ := exists_frequently_eq_list h𝒟.injective.2 h𝒟.action_pos.2
    (A := V.action (x a.1) - V.action (flip (x a.2))) (fun n => ⟨_, 𝒟.chord (D n)⟩) fun n => by
      obtain ⟨u, -, hu⟩ := hdisc n
      have h1 := hu.2.1.sum_action_le h hT
      rw [Fin.sum_univ_castSucc] at h1
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
      exact le_sub_iff_add_le.2 h1
  obtain ⟨φ, hφ, he⟩ := extraction_of_frequently_atTop he
  have hu n : ∃ (b : Fin k → ℝ) (b' : ℝ) (u : ℂ → Phase), (∀ z : ℍ, 𝒟.map (D (φ n)) z = u z) ∧
      IsDoubleDisc K p T L R V b b' (x a.1) (fun i => y (e i)) (flip (x a.2)) u := by
    obtain ⟨u, hu, hu'⟩ := hdisc (φ n)
    have key {k' : ℕ} {b : Fin k' → ℝ} {e' : Fin k' → Y} (hu' : IsDoubleDisc K p T L R V b
        (second (D (φ n))) (x a.1) (fun i => y (e' i)) (flip (x a.2)) u)
        (h1 : (⟨k', e'⟩ : Σ k, Fin k → Y) = ⟨k, e⟩) : ∃ b : Fin k → ℝ, IsDoubleDisc K p T L R V b
          (second (D (φ n))) (x a.1) (fun i => y (e i)) (flip (x a.2)) u := by
      cases h1
      exact ⟨b, hu'⟩
    obtain ⟨b, hb⟩ := key hu' (he n)
    exact ⟨b, _, u, hu, hb⟩
  choose b b' u hu hdisc using hu
  have hsum {k' : ℕ} {e' : Fin k' → Y} (h1 : (⟨k', e'⟩ : Σ k, Fin k → Y) = ⟨k, e⟩) :
      ∑ i, deg (e' i) = ∑ i, deg (e i) := by
    cases h1
    rfl
  have hdeg : degX a = ∑ i, deg (e i) + r := by
    rw [← hsum (he 0), ← (hr _).1 (hD _).1, (hD _).2]
  -- the limit disc
  obtain ⟨s, hs, q, hq, hsT⟩ := hlim a k e b b' u hdeg hdisc
  obtain ⟨c, c', hw⟩ := s.exists_isDoubleDisc_of_broken h hp hdisc hs
  obtain ⟨E, rfl, hE, -, hEz⟩ := h𝒟.exists_disc_of_isSame h s.mem_target hq hsT hw
  have hlist : (⟨𝒟.arity E, 𝒟.chord E⟩ : Σ k, Fin k → Y) = ⟨k, e⟩ :=
    congrArg (fun t : Σ k, (Fin k → ℝ) × (Fin k → Y) => (⟨t.1, t.2.2⟩ : Σ k, Fin k → Y)) hE
  have hiso' {k' : ℕ} {e' : Fin k' → Y} (h1 : (⟨k', e'⟩ : Σ k, Fin k → Y) = ⟨k, e⟩)
      (h2 : ∀ᶠ v in 𝓝[cylinderMaps T L R V (x (𝒟.top E).1) (Fin.snoc (fun i => y (e' i))
        (flip (x (𝒟.top E).2)) : Fin (k' + 1) → ι)] 𝒟.map E,
          HalfMap.IsMoved 𝒟.scalings (𝒟.map E) v) :
      ∀ᶠ v in 𝓝[cylinderMaps T L R V (x (𝒟.top E).1) (Fin.snoc (fun i => y (e i))
        (flip (x (𝒟.top E).2)) : Fin (k + 1) → ι)] 𝒟.map E,
          HalfMap.IsMoved 𝒟.scalings (𝒟.map E) v := by
    cases h1
    exact h2
  -- the discs of the subsequence are moved copies of it
  obtain ⟨n, hn⟩ := eventually_atTop.1 <| s.eventually_isMoved h hT hs h𝒟.hasScalings hq hsT
    (fun n => (hdisc n).1) (fun n => (hdisc n).2.1) hu hEz
      (hiso' hlist (hiso E ((hr E).2 (by rw [hdeg, hsum hlist]))))
  exact ⟨_, _, hφ (s.strictMono_index n.lt_succ_self),
    hmoved.trans (hmoved.symm (hn n le_rfl)) (hn (n + 1) n.le_succ)⟩

end KnotContact

end
