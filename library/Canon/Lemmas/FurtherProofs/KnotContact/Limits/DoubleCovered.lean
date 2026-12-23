/-
Covered buildings with two positive ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Covered
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleCounted
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleLimit
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleWord

/-!
# Covered buildings with two positive ends

Discs with two positive ends that break at all negative punctures of their upper limit run to a
covered building: the upper limit is a rigid disc with two positive ends of the upper data, and
rigid discs of the lower data hang at its negative punctures.

## Main result

* `KnotContact.DiscKind.HasDoubleDiscs.exists_covered`: the covered building.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact.DiscKind

open Compactness DiscKind.Count

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {X Y : Type} {𝒟' : DiscKind (X × X) Y} {second : 𝒟'.Disc → ℝ} {x : X → ι} {y : Y → ι} {a : X × X}
  {w : ChordWord Y} {m : ℤ} {v : ℕ → 𝒟'.Moduli a w m} {k : ℕ} {b : ℕ → Fin k → ℝ} {b' : ℕ → ℝ}
  {e : Fin k → Y} {u : ℕ → ℂ → Phase}

/-- **Covered discs with two positive ends.**  Discs that break at all punctures but the last one of
a disc of the upper data with two positive ends run to a building with discs at all its negative
punctures, if the limit discs are rigid. -/
theorem HasDoubleDiscs.exists_covered (hv : 𝒟'.HasDoubleDiscs K p T L R V flip x y v b b' e u)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯)
    (hp : ∀ i, (V.map i 1).1 = p → (V.map i (-1)).1 ≠ p) (hf : IsFlip V F flip)
    (h𝒟' : 𝒟'.IsRealisedDouble second id T L R V F flip x y)
    {𝒟 : DiscKind X Y} (h𝒟 : 𝒟.IsRealised id T L R V F 0 x y) {T₁ : Target} (hT₁ : T₁ ∈ 𝒯)
    {back : HalfMap → HalfMap} {𝒟₁ : DiscKind (X × X) X} {second₁ : 𝒟₁.Disc → ℝ}
    (h𝒟₁ : 𝒟₁.IsRealisedDouble second₁ back T₁ L R V F flip x x)
    (h₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
    (hscale : ∀ (c : ℕ → ℝ) (T' : Target), (∀ n, 0 < c n) →
      TendstoTarget (fun n => T.scale (c n)) T' → T'.IsSame T₁ → Tendsto c atTop atTop)
    {degX : X → ℤ} {deg : Y → ℤ} {r r₁ : ℤ}
    (hr : ∀ D, 𝒟.IsRigid D ↔ degX (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + r)
    (hr₁ : ∀ D, 𝒟₁.IsRigid D ↔
      degX (𝒟₁.top D).1 + degX (𝒟₁.top D).2 = ∑ i, degX (𝒟₁.chord D i) + r₁)
    (s : StarLimit 𝒯 L R V (fun _ => T) (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u
      (x a.1) (Fin.snoc (fun j => y (e j)) (flip (x a.2)) : Fin (k + 1) → ι))
    (hs : s.broken = {i | i ≠ s.source (Fin.last k)})
    (htop : ∃ r : ℝ, 0 < r ∧ s.target.IsSame (T₁.scale r))
    (hlow : ∀ i ≠ s.source (Fin.last k), ∃ r : ℝ, 0 < r ∧ (s.lowerTarget i).IsSame (T.scale r))
    {e₁ : Fin s.arity → X} (he₁ : ∀ i ≠ s.source (Fin.last k), s.chord i = x (e₁ i))
    (hdeg₁ : degX a.1 + degX a.2 = ∑ i with i ≠ s.source (Fin.last k), degX (e₁ i) + r₁)
    (hdeg : ∀ i ≠ s.source (Fin.last k),
      degX (e₁ i) = ∑ j with s.source j.castSucc = i, deg (e j) + r)
    (C₁ : 𝒟₁.Count) (C : 𝒟.Count) :
    ∃ t : C₁.Covered C a w m, ∀ ε > 0, ∀ᶠ n in atTop, v (s.index n) ∈ coveredNhd back t ε := by
  obtain ⟨ρ, hρ, hρT⟩ := htop
  have hs' : s.source (Fin.last k) ∉ s.broken := by simp [hs]
  -- the upper disc
  obtain ⟨N, τ, hτ, hdisc⟩ := s.exists_isDoubleDisc h.toIsSetting hp hv.isDoubleDisc hs'
  have hτ' (j : Fin N) : τ j.castSucc ≠ s.source (Fin.last k) := fun h =>
    (Fin.castSucc_lt_last j).ne (τ.injective (h.trans hτ.symm))
  have hbroken (j : Fin N) : τ j.castSucc ∈ s.broken := hs ▸ hτ' j
  have he₁' : (fun j : Fin N => s.chord (τ j.castSucc)) = fun j => x (e₁ (τ j.castSucc)) :=
    funext fun j => he₁ _ (hτ' j)
  have hchord : s.chord (τ (Fin.last N)) = flip (x a.2) := by
    rw [hτ, s.chord_source _ hs', Fin.snoc_last]
  rw [he₁'] at hdisc
  let σ (i : Fin s.arity) : Fin (Fintype.card {j // s.source j = i}) ≃o {j // s.source j = i} :=
    Fintype.orderIsoFinOfCardEq _ rfl
  obtain ⟨A, A', hA, hA', hword⟩ := hv.exists_words h h𝒟' s τ fun j => σ (τ j)
  have h2 : (fun i => s.chord (τ i)) =
      (Fin.snoc (fun i => x (e₁ (τ i.castSucc))) (flip (x a.2)) : Fin (N + 1) → ι) := by
    rw [← he₁']
    exact (Fin.snoc_init_self (α := fun _ => ι) fun i => s.chord (τ i)).symm.trans
      (congrArg (Fin.snoc _) hchord)
  have h3 : (Fin.snoc (fun i => s.point (τ i.castSucc)) (s.point (τ (Fin.last N))) :
      Fin (N + 1) → ℝ) = fun i => s.point (τ i) :=
    Fin.snoc_init_self (α := fun _ => ℝ) fun i => s.point (τ i)
  have hsum : ∑ i with i ≠ s.source (Fin.last k), degX (e₁ i) =
      ∑ j : Fin N, degX (e₁ (τ j.castSucc)) := by
    rw [Finset.sum_filter, ← τ.toEquiv.sum_comp, Fin.sum_univ_castSucc]
    simp [hτ, hτ']
  obtain ⟨i₁, g, s₁, hs₁, hg, hfib, -, hlist, hi₁⟩ := h𝒟₁.exists_index hf h hT₁ C₁ s.mem_target
    hρ hρT hdisc (A := A) (by rwa [h3, ← h2]) fun D hD hD' => (hr₁ D).2 <| by
      rw [hD, hdeg₁, hsum]
      exact congrArg (fun q : Σ k, Fin k → X => ∑ i, degX (q.2 i) + r₁) hD'.symm
  -- the lower discs
  have he₀ (j : Fin N) (l) : ∃ i : Fin k, i.castSucc = (σ (τ j.castSucc) l).1 :=
    Fin.exists_castSucc_eq.2 fun h => hτ' j (by rw [← (σ _ l).2, h])
  choose e₀ he₀ using he₀
  have hsum' (j : Fin N) : ∑ i with s.source i.castSucc = τ j.castSucc, deg (e i) =
      ∑ l, deg (e (e₀ j l)) := by
    refine (Finset.sum_nbij (e₀ j) (fun l _ => ?_) (fun l _ l' _ hl => ?_) (fun i hi => ?_)
      fun _ _ => rfl).symm
    · simpa [he₀] using (σ (τ j.castSucc) l).2
    · exact (σ _).injective (Subtype.ext (by rw [← he₀, ← he₀, hl]))
    · refine ⟨(σ _).symm ⟨i.castSucc, by simpa using hi⟩, Finset.mem_coe.2 (Finset.mem_univ _),
        Fin.castSucc_injective _ (by rw [he₀, OrderIso.apply_symm_apply])⟩
  choose U hU hU' using hv.exists_eq
  refine s.exists_covered h hT (fun n => (hv.isDoubleDisc n).1) h𝒟 h₁ hscale hr C i₁ hρ hρT hg hs₁
    hi₁ hlist (τ.injective.comp (Fin.castSucc_injective _)) ?_ (fun j => he₁ _ (hτ' j))
    (fun j => hlow _ (hτ' j)) (fun j => σ (τ j.castSucc)) (e' := fun j l => e (e₀ j l))
    (fun j l => ?_) (fun j => (hdeg _ (hτ' j)).trans (congrArg (· + r) (hsum' j)))
    (fun j => hA' j.castSucc (hbroken j)) ?_ ?_ hU hU'
  · ext i
    rw [hs]
    refine ⟨fun hi => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 fun h4 : τ.symm i = Fin.last N =>
        hi (by rw [← hτ, ← h4, τ.apply_symm_apply])
      exact ⟨j, by simp [hj]⟩
    · rintro ⟨j, rfl⟩
      exact hτ' j
  · rw [← he₀, Fin.snoc_castSucc]
  · simp [hfib, (hv.exists_hasClasses h h𝒟').1]
  · have h4 := hword (Fin.snoc (fun j : Fin N => alternatingWord (fun l =>
      ofAdd (A' j.castSucc l 0, A' j.castSucc l 1)) fun l => some (e (e₀ j l))) (chordLetter none))
      (fun j hj => ?_) (fun i j hij hj => ?_) 1
    · rw [h4, substWord_snoc, readWord_mul, readWord_mul, readWord_chordLetter, Option.elim_none]
      exact (readWord_substWord_mul _ (fun j => readWord_alternatingWord_some _ _) _).trans
        (mul_one _)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h5 : j = Fin.last N =>
        hs' (by rwa [← hτ, ← h5])
      simp only [Fin.snoc_castSucc, ← he₀]
    · obtain rfl : j = Fin.last N := by
        by_contra hj'
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj'
        exact hj (hbroken j)
      rw [(s.tendstoStar.existsUnique _ hj).unique hij hτ.symm, Fin.snoc_last, Fin.snoc_last]

end KnotContact.DiscKind
