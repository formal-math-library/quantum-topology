/-
Discs that run to buildings with discs at all punctures of an upper disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Counted
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.JointWord
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearMoved

/-!
# Covered discs

Discs of a cobordism that break at all punctures of a disc of the upper data run to a building with
discs of the cobordism at all its punctures, if the discs of the limit are rigid.

## Main results

* `KnotContact.Compactness.StarLimit.exists_covered`: discs below a disc that is counted.
* `KnotContact.DiscKind.HasDiscs.exists_covered`: discs with one positive end.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness DiscKind.Count

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T T₁ : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {X X' Y : Type} {k : ℕ}

/-- If the scalings of a target that tend to another one are large, only the identity keeps it. -/
theorem Compactness.Target.HasScalings.eq_bot {G : Subgroup ℝˣ} (hT : T.HasScalings G)
    (hscale : ∀ (c : ℕ → ℝ) (T' : Target), (∀ n, 0 < c n) →
      TendstoTarget (fun n => T.scale (c n)) T' → T'.IsSame T₁ → Tendsto c atTop atTop)
    {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) {T' : Target} (h : TendstoTarget (fun n => T.scale (c n)) T')
    (hT' : T'.IsSame T₁) : G = ⊥ := by
  obtain ⟨-, h2⟩ | ⟨h1, -⟩ := hT
  · have h3 (n : ℕ) : (T.scale (c n)).IsSame (T.scale 1) :=
      (h2 _ (hc n)).trans (h2 1 one_pos).symm
    exact absurd (hscale (fun _ => 1) _ (fun _ => one_pos)
      ⟨h.1.congr isOpen_punctured fun n => (h3 n).1, h.2.congr isOpen_punctured fun n => (h3 n).2⟩
        hT') (not_tendsto_const_atTop 1 _)
  · exact h1

/-- **Discs below an upper disc.**  Let a sequence of discs converge to a building of two levels
whose upper disc is the counted disc `i₁`, up to an affine map and a scaling, and let discs hang at
the punctures `τ j` that belong to those of the counted disc.  Then the sequence runs to a building
with discs at all punctures of the counted disc. -/
theorem Compactness.StarLimit.exists_covered {𝒟 : DiscKind X Y} {𝒟₁ : DiscKind X' X}
    {𝒟' : DiscKind X' Y} {x : X → ι} {y : Y → ι} {b : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι}
    {e : Fin k → ι} (s : StarLimit 𝒯 L R V (fun _ => T) b u c e) (h : IsFramedSetting 𝒯 L R V F)
    (hT : T ∈ 𝒯) (hb : ∀ n, StrictMono (b n)) (h𝒟 : 𝒟.IsRealised id T L R V F κ x y)
    (h₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
    (hscale : ∀ (c : ℕ → ℝ) (T' : Target), (∀ n, 0 < c n) →
      TendstoTarget (fun n => T.scale (c n)) T' → T'.IsSame T₁ → Tendsto c atTop atTop)
    {degX : X → ℤ} {deg : Y → ℤ} {r : ℤ}
    (hr : ∀ D, 𝒟.IsRigid D ↔ degX (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + r) (C : 𝒟.Count)
    -- the upper disc
    {back : HalfMap → HalfMap} {C₁ : 𝒟₁.Count} {a : X'} (i₁ : C₁.index a) {ρ : ℝ} (hρ : 0 < ρ)
    (hρT : s.target.IsSame (T₁.scale ρ)) {g : SL(2, ℝ)} (hg : g 1 0 = 0) {s₁ : ℝˣ}
    (hs₁ : s₁ ∈ 𝒟₁.scalings)
    (hi₁ : ∀ z : ℍ, back (𝒟₁.map (C₁.disc i₁)) z = scaleFibre (s₁ * ρ) (s.map (g • z : ℍ)))
    {N : ℕ} {τ : Fin N → Fin s.arity} {e₁ : Fin N → X}
    {β : Fin (N + 1) → Multiplicative (ℤ × ℤ)}
    (hβ : (⟨𝒟₁.arity (C₁.disc i₁), 𝒟₁.puncture (C₁.disc i₁), 𝒟₁.chord (C₁.disc i₁), C₁.arc i₁⟩ :
      BoundaryList X) = ⟨N, fun j => (s.point (τ j) - g 0 0 * g 0 1) / g 0 0 ^ 2, e₁, β⟩)
    -- the lower discs
    (hτ : Function.Injective τ) (hs : s.broken = range τ) (he₁ : ∀ j, s.chord (τ j) = x (e₁ j))
    (hlow : ∀ j, ∃ r : ℝ, 0 < r ∧ (s.lowerTarget (τ j)).IsSame (T.scale r))
    {M : Fin N → ℕ} (σ : ∀ j, Fin (M j) ≃o {i // s.source i = τ j}) {e' : ∀ j, Fin (M j) → Y}
    (he' : ∀ j l, e (σ j l) = y (e' j l)) (hdeg : ∀ j, degX (e₁ j) = ∑ l, deg (e' j l) + r)
    {A : ∀ j, Fin (M j + 1) → Fin 3 → ℤ}
    (hA : ∀ j, S.HasClasses (s.lower (τ j)) (fun l => s.lowerPoint (σ j l))
      (fun l => F (e (σ j l))) (F (s.chord (τ j))) (A j))
    -- the discs of the sequence
    {m : ℤ} (hm : m = C₁.fibre i₁ + ∑ j, κ (∑ l, A j l 2)) {w : ChordWord Y}
    (hw : w = substWord β fun j => alternatingWord (fun l => ofAdd (A j l 0, A j l 1)) (e' j))
    {v : ℕ → 𝒟'.Moduli a w m} {U : ℕ → 𝒟'.maps a w m} (hU : ∀ n, MapModuli.mk _ (U n) = v n)
    (hUu : ∀ n (z : ℍ), (U n).1 z = u n z) :
    ∃ t : C₁.Covered C a w m, ∀ ε > 0, ∀ᶠ n in atTop, v (s.index n) ∈ coveredNhd back t ε := by
  have hlim := s.tendsto_target.scale_div hρ hρT
  have hpos (n : ℕ) : 0 < (s.factor n)⁻¹ / ρ := div_pos (inv_pos.2 (s.pos n).2) hρ
  have hbot : 𝒟.scalings = ⊥ := h𝒟.hasScalings.eq_bot hscale hpos hlim.1 hlim.2
  have hfac := hscale _ _ hpos hlim.1 hlim.2
  have hmem (j : Fin N) : τ j ∈ s.broken := hs ▸ mem_range_self j
  -- the counted discs below
  have hdisc (j : Fin N) : ∃ (l : C.index (e₁ j)) (g' : SL(2, ℝ)) (r' : ℝ), g' 1 0 = 0 ∧ 0 < r' ∧
      (s.lowerTarget (τ j)).IsSame (T.scale r') ∧
      (∀ z : ℍ, 𝒟.map (C.disc l) z = scaleFibre r' (s.lower (τ j) (g' • z : ℍ))) ∧
        C.fibre l = κ (∑ i, A j i 2) ∧ C.toDiscCount.word l =
          alternatingWord (fun i => ofAdd (A j i 0, A j i 1)) (e' j) := by
    obtain ⟨r', hr', hT'⟩ := hlow j
    obtain ⟨hT₂, hdisc⟩ := s.isEndDisc_lower _ (hmem j)
    have h1 := hdisc.comp_equiv (σ j).toEquiv
    have h2 := hA j
    simp only [he₁, RelIso.coe_fn_toEquiv, he'] at h1 h2
    have h3 : StrictMono fun l => s.lowerPoint (σ j l) := fun i i' hi =>
      s.lowerPoint_lt hb (hmem j) (σ j i).2 (σ j i').2 ((σ j).strictMono hi)
    obtain ⟨l, g', s', hs', hg', hm, hw, hl⟩ :=
      h𝒟.exists_index h hT hr C hT₂ hr' hT' h3 (hdeg j) h1 h2
    rw [hbot, Subgroup.mem_bot] at hs'
    exact ⟨l, g', r', hg', hr', hT', fun z => by simpa [hs'] using hl z, hm,
      congrArg (fun q : BoundaryList Y => alternatingWord q.2.2.2 q.2.2.1) hw⟩
  choose l g' r' hg' hr' hr'T hl hlm hlw using hdisc
  -- the discs of the sequence are near them
  have hE (i : Fin s.arity) (hi : i ∈ s.broken) : ∃ (E : HalfMap) (g' : SL(2, ℝ)) (r' : ℝ),
      (∀ j, τ j = i → E = 𝒟.map (C.disc (l j))) ∧
        Tendsto (fun n => 1 / (s.factor n * s.lowerFactor n i)) atTop (𝓝 r') ∧
        g' 1 0 = 0 ∧ r' ≠ 0 ∧ ∀ z : ℍ, E z = scaleFibre r' (s.lower i (g' • z : ℍ)) := by
    obtain ⟨j, rfl⟩ := hs ▸ hi
    refine ⟨_, g' j, r' j, fun j' hj' => by rw [hτ hj'], ?_, hg' j, (hr' j).ne', hl j⟩
    refine Target.HasScalings.tendsto (hbot ▸ h𝒟.hasScalings) (fun n => one_div_pos.2
      (mul_pos (s.pos n).2 (s.tendstoStar.pos n _ hi).2.1)) ?_ (hr' j) (hr'T j)
    simpa only [Target.scale_scale, one_div, mul_inv] using s.tendsto_lowerTarget _ hi
  choose! E g₂ r₂ hEl hE' hE using hE
  have hs₁0 : 0 < (s₁ : ℝ) := by
    rwa [h₁, Units.mem_posSubgroup] at hs₁
  have hnear {ε : ℝ} (hε : 0 < ε) := s.eventually_isNearMap_move hUu hg (mul_pos hs₁0 hρ).ne' hi₁
    (f := fun n => s₁ * ρ * s.factor n)
    (tendsto_const_nhds.congr fun n => (mul_div_cancel_right₀ _ (s.pos n).2.ne').symm)
    (fun i hi => hE i hi) (f' := fun _ _ => 1) (fun i hi => hE' i hi) hε
  have hsmall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, s₁ * ρ * s.factor n < ε := by
    have h2 := hfac.inv_tendsto_atTop.const_mul (s₁ : ℝ)
    rw [mul_zero] at h2
    refine (h2.eventually_lt_const hε).mono fun n hn => ?_
    simpa [div_eq_mul_inv, mul_assoc] using hn
  -- the counted upper disc has the punctures and arcs of the limit disc
  have key {N' : ℕ} {q : Fin N' → ℝ} {c : Fin N' → X} {β' : Fin (N' + 1) → Multiplicative (ℤ × ℤ)}
      (h2 : (⟨N', q, c, β'⟩ : BoundaryList X) =
        ⟨N, fun j => (s.point (τ j) - g 0 0 * g 0 1) / g 0 0 ^ 2, e₁, β⟩) :
      ∃ l' : ∀ j, C.index (c j), (substWord β' (fun j => C.toDiscCount.word (l' j)) = w ∧
        C₁.fibre i₁ + ∑ j, C.fibre (l' j) = m) ∧ ∀ ε > 0, ∀ᶠ n in atTop,
          IsNearBuilding {c | c ∈ 𝒟₁.scalings ∧ (c : ℝ) < ε} 𝒟.scalings
            (back (𝒟₁.map (C₁.disc i₁))) (fun j => 𝒟.map (C.disc (l' j)))
            (fun j => ((q j : ℝ) : OnePoint ℝ)) (fun _ => OnePoint.infty) ε (U (s.index n)).1 := by
    obtain rfl : N' = N := congrArg Sigma.fst h2
    obtain ⟨rfl, h3⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    refine ⟨l, ⟨by simp only [hw, hlw], by simp only [hm, hlm]⟩, fun ε hε => ?_⟩
    filter_upwards [hnear hε, hsmall hε] with n ⟨k, _, hk, hk'⟩ hn
    have h4 := mul_pos (mul_pos hs₁0 hρ) (s.pos n).2
    refine ⟨k, Units.mk0 _ h4.ne', ⟨by rwa [h₁, Units.mem_posSubgroup], hn⟩, hk, fun j => ?_⟩
    obtain ⟨k', -, h5, h6, h7⟩ := hk' (τ j) (hmem j)
    rw [hEl _ (hmem j) j rfl] at h7
    exact ⟨k', 1, one_mem _, h5, h6, h7⟩
  obtain ⟨l', hl1, hl2⟩ := key hβ
  exact ⟨⟨⟨i₁, l'⟩, hl1⟩, fun ε hε => (hl2 ε hε).mono fun n hn => ⟨U (s.index n), hn, hU _⟩⟩

/-- **Covered discs.**  Discs that break at all punctures of a disc of the upper data run to a
building with discs at all its punctures, if the limit discs are rigid. -/
theorem DiscKind.HasDiscs.exists_covered {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {a : X}
    {w : ChordWord Y} {m : ℤ} {v : ℕ → 𝒟.Moduli a w m} {b : ℕ → Fin k → ℝ} {e : Fin k → Y}
    {u : ℕ → ℂ → Phase} (hv : 𝒟.HasDiscs T L R V x y v b e u)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) (h𝒟 : 𝒟.IsRealised id T L R V F κ x y)
    (hT₁ : T₁ ∈ 𝒯) {back : HalfMap → HalfMap} {𝒟₁ : DiscKind X X}
    (h𝒟₁ : 𝒟₁.IsRealised back T₁ L R V F κ x x) (h₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
    (hscale : ∀ (c : ℕ → ℝ) (T' : Target), (∀ n, 0 < c n) →
      TendstoTarget (fun n => T.scale (c n)) T' → T'.IsSame T₁ → Tendsto c atTop atTop)
    {degX : X → ℤ} {deg : Y → ℤ} {r r₁ : ℤ}
    (hr : ∀ D, 𝒟.IsRigid D ↔ degX (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + r)
    (hr₁ : ∀ D, 𝒟₁.IsRigid D ↔ degX (𝒟₁.top D) = ∑ i, degX (𝒟₁.chord D i) + r₁)
    (s : StarLimit 𝒯 L R V (fun _ => T) b u (x a) fun j => y (e j)) (hs : s.broken = univ)
    (htop : ∃ r : ℝ, 0 < r ∧ s.target.IsSame (T₁.scale r))
    (hlow : ∀ i, ∃ r : ℝ, 0 < r ∧ (s.lowerTarget i).IsSame (T.scale r)) {e₁ : Fin s.arity → X}
    (he₁ : ∀ i, s.chord i = x (e₁ i)) (hdeg₁ : degX a = ∑ i, degX (e₁ i) + r₁)
    (hdeg : ∀ i, degX (e₁ i) = ∑ j with s.source j = i, deg (e j) + r) (C₁ : 𝒟₁.Count)
    (C : 𝒟.Count) :
    ∃ t : C₁.Covered C a w m, ∀ ε > 0, ∀ᶠ n in atTop, v (s.index n) ∈ coveredNhd back t ε := by
  obtain ⟨ρ, hρ, hρT⟩ := htop
  have hmem (i : Fin s.arity) : i ∈ s.broken := hs ▸ mem_univ i
  let σ (i : Fin s.arity) : Fin (Fintype.card {j // s.source j = i}) ≃o {j // s.source j = i} :=
    Fintype.orderIsoFinOfCardEq _ rfl
  obtain ⟨A, A', hA, hA', hword⟩ := hv.exists_words h h𝒟 s σ
  obtain ⟨hw, hm⟩ := hword _ _ (fun i _ => ⟨rfl, rfl⟩) fun j hj => absurd (hmem _) hj
  have hdisc := s.isEndDisc
  rw [funext he₁] at hdisc
  simp only [he₁] at hA
  obtain ⟨i₁, g, s₁, hs₁, hg, hfib, hlist, hi₁⟩ := h𝒟₁.exists_index h hT₁ hr₁ C₁ s.mem_target hρ hρT
    s.strictMono_point hdeg₁ hdisc hA
  choose U hU hU' using hv.exists_eq
  refine s.exists_covered h hT hv.strictMono h𝒟 h₁ hscale hr C i₁ hρ hρT hg hs₁ hi₁ (τ := id) hlist
    Function.injective_id (by rw [hs, range_id]) he₁ hlow σ (fun _ _ => rfl)
    (fun i => (hdeg i).trans (congrArg (· + r) ?_)) (fun i => (hA' i (hmem i)).2)
    (by rw [hm, hfib]) hw hU hU'
  exact (Finset.sum_subtype _ (by simp) _).trans ((σ i).toEquiv.sum_comp fun j => deg (e j)).symm

end KnotContact
