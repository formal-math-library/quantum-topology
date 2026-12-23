/-
Readings of two joined maps of the shell agree.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PointChange
import Canon.Lemmas.FloerLinks.Ball.CoordChange.SegmentExists

/-!
# Readings of joined maps agree

Along a family of maps of the shell every time has a segment off the surface, which stays off for
nearby times.  So the interval of times is cut into finitely many pieces with one segment each, and
readings at the ends of each piece agree.  A chain of families then gives the agreement for joined
maps.

## Main results

* `FloerLinks.Ball.ShellFrame.agree_of_family`: readings at the two ends of a family agree.
* `FloerLinks.Ball.ShellFrame.agree_of_joined`,
  `FloerLinks.Ball.ShellFrame.agree_of_shellJoined`: readings of joined maps agree.
-/

open FoamCat Set Function Metric Filter Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball.ShellFrame

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

variable {X Y : BallLink} {R : ShellFrame X Y}

section

variable {N : ℕ} {k : Type} [CommRing k] (hrot : RotationsAgree N k) (hM : HasLinkMaps N k)
  (hP : HasChartPaths) (hind : IsPathIndependent N k)
include hrot hM hP hind

/-- **Readings at the two ends of a family agree.** -/
theorem agree_of_family {F : ℝ → E₄ → E₄} (hF : IsShellFamily F) {q q' : S₃} {τ τ' : R3 → S₃}
    {a a' : LinkChart X} {b b' : LinkChart Y} {T : Knot.LinkCobordism a.link b.link}
    {T' : Knot.LinkCobordism a'.link b'.link} (hT : R.IsShellReading (F 0) q τ T)
    (hT' : R.IsShellReading (F 1) q' τ' T') : Agree N k T T' := by
  have hopen : ∀ p : S₃, IsOpen {s : Icc (0 : ℝ) 1 | R.SegmentOff (F s) p} := fun p =>
    isOpen_iff_mem_nhds.2 fun s hs =>
      (nhdsWithin_eq_map_subtype_coe s.2 ▸ eventually_segmentOff hF s.2 hs :)
  obtain ⟨t, ht0, hmono, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc
    zero_le_one hopen fun s _ => by
      obtain ⟨p, -, hp⟩ := exists_segmentOff (hF.isShellMap s s.2) isOpen_univ
        ⟨R.omitted, mem_univ _⟩
      exact mem_iUnion.2 ⟨p, hp⟩
  have key : ∀ n, ∀ {p : S₃} {σ : R3 → S₃} {c : LinkChart X} {d : LinkChart Y}
      {U : Knot.LinkCobordism c.link d.link}, R.IsShellReading (F (t n)) p σ U →
      Agree N k T U := by
    intro n
    induction n with
    | zero =>
      intro p σ c d U hU
      rw [ht0] at hU
      exact agree_of_readings hrot hM hP hind hT hU
    | succ n ih =>
      intro p σ c d U hU
      obtain ⟨r, hr⟩ := ht n
      set α : ℝ → ℝ := fun u => (t n : ℝ) + u * ((t (n + 1) : ℝ) - t n)
      have hle : (t n : ℝ) ≤ t (n + 1) := hmono (Nat.le_succ n)
      have hα : ∀ u ∈ Icc (0 : ℝ) 1, α u ∈ Icc (t n : ℝ) (t (n + 1)) := fun u hu =>
        ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
      have hαI : MapsTo α (Icc 0 1) (Icc 0 1) := fun u hu =>
        ⟨(t n).2.1.trans (hα u hu).1, (hα u hu).2.trans (t (n + 1)).2.2⟩
      have hG : IsShellFamily fun u => F (α u) := hF.reparam (by fun_prop) hαI
      have hGoff : ∀ u ∈ Icc (0 : ℝ) 1, R.SegmentOff (F (α u)) r := fun u hu =>
        hr (a := ⟨α u, hαI hu⟩) ⟨(hα u hu).1, (hα u hu).2⟩
      have hτ := isSphereChart_standardChart r
      have e0 : F (α 0) = F (t n) := by simp [α]
      have e1 : F (α 1) = F (t (n + 1)) := by simp [α]
      obtain ⟨c₀, d₀, U₀, hU₀⟩ := exists_isShellReading (R := R)
        (hF.isShellMap _ (t n).2) hτ (e0 ▸ hGoff 0 ⟨le_rfl, zero_le_one⟩)
      obtain ⟨c₁, d₁, U₁, hU₁⟩ := exists_isShellReading (R := R)
        (hF.isShellMap _ (t (n + 1)).2) hτ (e1 ▸ hGoff 1 ⟨zero_le_one, le_rfl⟩)
      exact Agree.trans hM hP hind (ih hU₀) <| Agree.trans hM hP hind
        (agree_of_shellFamily hM hP hind hG hτ hGoff (fun x _ => congrFun e0 x)
          (fun x _ => congrFun e1 x) hU₀ hU₁)
        (agree_of_readings hrot hM hP hind hU₁ hU)
  exact key m (p := q') (σ := τ') (U := T') (by rw [hm m le_rfl]; exact hT')

/-- **Readings of joined maps agree**, once cobordisms carried by rotations do. -/
theorem agree_of_joined {D E : E₄ → E₄} (h : ShellJoined D E) {q q' : S₃}
    {τ τ' : R3 → S₃} {a a' : LinkChart X} {b b' : LinkChart Y}
    {T : Knot.LinkCobordism a.link b.link} {T' : Knot.LinkCobordism a'.link b'.link}
    (hT : R.IsShellReading D q τ T) (hT' : R.IsShellReading E q' τ' T') : Agree N k T T' := by
  suffices H : ∀ E', EqOn E' E roundShell → ∀ {p : S₃} {σ : R3 → S₃} {c : LinkChart X}
      {d : LinkChart Y} {U : Knot.LinkCobordism c.link d.link}, R.IsShellReading E' p σ U →
      Agree N k T U from H E (fun _ _ => rfl) hT'
  clear hT'
  induction h with
  | refl =>
    intro E' he p σ c d U hU
    exact agree_of_readings hrot hM hP hind hT (hU.congr hT.1 he.symm)
  | tail _ hs ih =>
    intro E' he p σ c d U hU
    obtain ⟨F, hF, h0, h1⟩ := hs
    have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨r, -, hr⟩ := exists_segmentOff (hF.isShellMap 0 I0) isOpen_univ
      ⟨R.omitted, mem_univ _⟩
    obtain ⟨c₀, d₀, U₀, hU₀⟩ := exists_isShellReading (R := R) (hF.isShellMap 0 I0)
      (isSphereChart_standardChart r) hr
    exact Agree.trans hM hP hind (ih _ h0 hU₀)
      (agree_of_family hrot hM hP hind hF hU₀
        (hU.congr (hF.isShellMap 1 ⟨zero_le_one, le_rfl⟩) fun x hx => (h1 hx).trans (he hx).symm))

end

/-- **Readings of joined maps agree.** -/
theorem agree_of_shellJoined {N : ℕ} {k : Type} [Field k] (hN : 2 ≤ N) (hM : HasLinkMaps N k)
    (hP : HasChartPaths) (hind : IsPathIndependent N k)
    (hSB : ∀ n, Lasagna.SphereBlind (linkFunctor hM n))
    (hFT : ∀ n, Lasagna.ForgetsTurns (linkFunctor hM n)) {D E : E₄ → E₄} (h : ShellJoined D E)
    {q q' : S₃} {τ τ' : R3 → S₃} {a a' : LinkChart X} {b b' : LinkChart Y}
    {T : Knot.LinkCobordism a.link b.link} {T' : Knot.LinkCobordism a'.link b'.link}
    (hT : R.IsShellReading D q τ T) (hT' : R.IsShellReading E q' τ' T') : Agree N k T T' :=
  agree_of_joined (rotationsAgree hN hM hP hind hSB hFT) hM hP hind h hT hT'

end FloerLinks.Ball.ShellFrame

end
