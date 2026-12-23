/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Attach.Thirds
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Annulus
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Halves
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Choices

/-!
# The collar at an inserted coupon

A coupon is inserted in half an arc of a ribbon graph.  The exterior of the new graph, shifted to
that of the old one, is the latter with a collar attached along the annulus around the half.  The
other ends of the collar are the annuli around the three new halves of arcs.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.exists_attachment`: the attached collar.
-/

open Function Set RibbonGraphB DefectTQFT HQFT
open FurtherTheorems.GraphHQFT
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Manifold unitInterval Real

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.Insertion

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ') {B : Γ.StripMap}
  (hB : ∀ ζ ∈ Icc (-1 : ℝ) 1, B.map (J.whole, true) (1, ζ) = (1, ζ)) {j : W.W → W.W}
  (h₁ : ∀ a : Γ.Flank, a.1 ≠ (J.whole, true) → ∀ p ∈ stripBox,
    j (sheet (J.half a.1, a.2) p) = sheet a (B.map a.1 p))
  (h₂ : ∀ e o, ∀ p ∈ stripBox, j (sheet ((J.piece e, e), o) p) = sheet ((J.whole, true), o == e)
    (B.map (J.whole, true) ((bif e then p.1 else 2 - p.1) / 3, p.2)))
  (h₃ : ∀ o, ∀ p ∈ stripBox, j (sheet ((J.piece false, true), o) p) =
    sheet ((J.whole, true), o) (B.map (J.whole, true) ((2 + p.1) / 3, p.2)))
  {g : C(↥Γ.supportᶜ, X)} {η : ∀ q, Path (g q) x} {κ : Type}
  {tri : (Γ.Flank × Bool) ⊕ κ → C(stdSimplex ℝ (Fin 3), W.W)}
  {f : (Γ'.Flank × Bool) ⊕ κ → C(stdSimplex ℝ (Fin 3), W.W)}
  (ht₁ : ∀ c, tri (.inl c) = backwards (B.face (fun a => a.2 != a.1.2) c))
  (ht₂ : ∀ t q, tri (.inr t) q ∈ (𝓡∂ (2 + 1)).boundary W.W)
  (hf₁ : ∀ c q, f (.inl c) q = j (backwards (sheetFace c.1 (c.1.2 != c.1.1.2) c.2) q))
  (hf₂ : ∀ t, f (.inr t) = tri (.inr t))

include hB h₁ h₂ h₃ ht₁ ht₂ hf₁ hf₂

/-- **The collar at an inserted coupon**, attached to the exterior of the graph without it. -/
theorem exists_attachment (hP : (Γ.region g η tri).IsRegular)
    (φ : FundamentalGroup.Concat X x ≃* G) :
    ∃ A : (Γ.region g η tri).Attachment f φ (slotPattern.collarSystem id) (Fin 4),
      A.first = (fun m => .inl (ringSheet (J.whole, true) m)) ∧
      (∀ m q, faceMapping (slotPattern.collarSystem id) (A.second m) q = slotFace false true m q) ∧
      (∀ e m q, A.place (slotFace true e m q) = f (.inl (ringSheet (J.piece e, e) m)) q) ∧
      ∀ m q, A.place (slotFace false false m q) =
        f (.inl (ringSheet (J.piece false, true) m)) q := by
  obtain ⟨β, hβ⟩ := B.exists_band (J.whole, true)
  -- the old annulus, the new ones and the other triangles of the sheets
  have old : ∀ m q, β (ring m q) = tri (.inl (ringSheet (J.whole, true) m)) q := fun m q => by
    rw [ht₁, B.backwards_ringSheet _ fun _ => rfl]
    exact hβ m _ (ringAngle_mem m q) ⟨_, ringHeight_mem m q⟩
  have new : ∀ h m q, f (.inl (ringSheet h m)) q =
      j (sheet (ringSheet h m).1 (ringHeight m q, 1 - 2 * ringAngle m q)) := fun h m q => by
    have e := (StripMap.refl Γ').backwards_ringSheet (ρ := fun a => a.2 != a.1.2) h
      (fun _ => rfl) m q
    exact (hf₁ _ q).trans (congrArg j e)
  have new₁ : ∀ e m q, f (.inl (ringSheet (J.piece e, e) m)) q = β (third true e (ring m q)) :=
    fun e m q => by
      have e₂ : (ringLeft m != true) = ((ringLeft m != e) == e) := by
        cases ringLeft m <;> cases e <;> rfl
      refine (new _ m q).trans ((h₂ e _ _ (ringPoint_mem m q)).trans (Eq.trans ?_
        (hβ m _ (ringAngle_mem m q) ⟨_, thirdHeight_mem true e (ringHeight_mem m q)⟩).symm))
      rw [ringSheet, e₂]
      rfl
  have new₂ : ∀ m q, f (.inl (ringSheet (J.piece false, true) m)) q =
      β (third false false (ring m q)) := fun m q =>
    (new _ m q).trans ((h₃ _ _ (ringPoint_mem m q)).trans
      (hβ m _ (ringAngle_mem m q) ⟨_, thirdHeight_mem false false (ringHeight_mem m q)⟩).symm)
  have same : ∀ h ≠ (J.whole, true), ∀ m, f (.inl (ringSheet (J.half h) m)) =
      tri (.inl (ringSheet h m)) := fun h hh m => ContinuousMap.ext fun q => by
    rw [new, ht₁, B.backwards_ringSheet _ fun _ => rfl]
    exact h₁ (h, _) hh _ (ringPoint_mem m q)
  -- other triangles
  have other : ∀ i ∉ range fun m => (.inl (ringSheet (J.whole, true) m) : (Γ.Flank × Bool) ⊕ κ),
      (∃ h ≠ (J.whole, true), ∃ m, i = .inl (ringSheet h m)) ∨ ∃ t, i = .inr t := by
    rintro (c | t) hi
    · obtain ⟨m, hm⟩ := exists_ringSheet c
      exact .inl ⟨c.1.1, fun h => hi ⟨m, congrArg Sum.inl (h ▸ hm)⟩, m, congrArg Sum.inl hm.symm⟩
    · exact .inr ⟨t, rfl⟩
  -- the points of the old annulus
  have hβ₁ : ∀ z, ∃ o, ∃ p ∈ stripBox, p.1 = z.2 ∧ β z = sheet ((J.whole, true), o)
      (B.map (J.whole, true) p) := fun z => by
    obtain ⟨m, q, rfl⟩ := exists_ring_eq z
    exact ⟨_, _, ringPoint_mem m q, rfl, hβ m _ (ringAngle_mem m q) ⟨_, ringHeight_mem m q⟩⟩
  have fold : ∀ z z', β z = β z' → z = z' ∨ (z.2 : ℝ) = 1 ∧ (z'.2 : ℝ) = 1 := fun z z' h => by
    obtain ⟨m, q, rfl⟩ := exists_ring_eq z
    obtain ⟨m', q', rfl⟩ := exists_ring_eq z'
    have h' := (hβ m _ (ringAngle_mem m q) ⟨_, ringHeight_mem m q⟩).symm.trans
      (h.trans (hβ m' _ (ringAngle_mem m' q') ⟨_, ringHeight_mem m' q'⟩))
    rcases sheet_half_cases (a := (ringSheet (J.whole, true) m).1)
      (b := (ringSheet (J.whole, true) m').1) rfl (ringPoint_mem m q) (ringPoint_mem m' q')
      ((B.sheet_eq_iff (ringPoint_mem m q) (ringPoint_mem m' q')).1 h') with h | ⟨h, h₁⟩
    · exact .inr h
    have h₀ : 1 - 2 * ringAngle m q = 1 - 2 * ringAngle m' q' := congrArg Prod.snd h
    refine .inl (ring_eq_ring_iff.2 ⟨congrArg Prod.fst h, by linarith, h₁.imp (fun h₁ => ?_) ?_⟩)
    · refine ringLeft_eq_iff.1 ?_
      have h₁ : (ringLeft m != true) = (ringLeft m' != true) := h₁
      simpa using h₁
    · exact Or.imp (fun h : 1 - 2 * ringAngle m q = 1 => by linarith)
        fun h : 1 - 2 * ringAngle m q = -1 => by linarith
  have meet : ∀ i ∉ range fun m => (.inl (ringSheet (J.whole, true) m) : (Γ.Flank × Bool) ⊕ κ),
      ∀ q z, tri i q = β z → (z.2 : ℝ) = 0 ∨ (z.2 : ℝ) = 1 := fun i hi q z h' => by
    obtain ⟨o, p, hp, hz, e⟩ := hβ₁ z
    rw [← hz]
    rcases other i hi with ⟨h, hh, m, rfl⟩ | ⟨t, rfl⟩
    · rw [ht₁, B.backwards_ringSheet _ fun _ => rfl, e] at h'
      rcases (sheet_cases (ringPoint_mem m q) hp ((B.sheet_eq_iff (a := (ringSheet h m).1)
        (b := ((J.whole, true), o)) (ringPoint_mem m q) hp).1 h')).2 with ⟨h, -⟩ | ⟨b, -, h, -⟩
      · exact (hh h).elim
      · cases b
        exacts [.inl h, .inr h]
    · have h₀ := ht₂ t q
      rw [h', e, sheet_mem_boundary_iff ((B.bijOn _).mapsTo hp)] at h₀
      have h₂ := (B.bijOn (J.whole, true)).mapsTo hp
      have h₃ : ((1, (B.map (J.whole, true) p).2) : ℝ × ℝ) ∈ stripBox := ⟨by norm_num, h₂.2⟩
      have h₄ : B.map (J.whole, true) p = (1, (B.map (J.whole, true) p).2) := Prod.ext h₀.2 rfl
      exact .inr (congrArg Prod.fst ((B.bijOn _).injOn hp h₃ (h₄.trans (hB _ h₂.2).symm)))
  have all : ∀ i, (∃ i' ∉ range fun m => (.inl (ringSheet (J.whole, true) m) :
      (Γ.Flank × Bool) ⊕ κ), f i = tri i') ∨ ∃ o e m, (o, e) ≠ (false, true) ∧
        ∀ q, f i q = β (third o e (ring m q)) := by
    rintro (c | t)
    · obtain ⟨m, hm⟩ := exists_ringSheet c
      rcases J.half_cases c.1.1 with ⟨h, hh⟩ | ⟨e, he⟩
      · by_cases h' : h = (J.whole, true)
        · refine .inr ⟨false, false, m, by simp, fun q => ?_⟩
          rw [← new₂, ← hm, ← hh, h', J.half_whole]
          rfl
        · refine .inl ⟨.inl (ringSheet h m), ?_, ?_⟩
          · rintro ⟨m', hm'⟩
            exact h' (congrArg (fun c : Γ.Flank × Bool => c.1.1) (Sum.inl_injective hm')).symm
          · rw [← hm, ← hh]
            exact same h h' m
      · exact .inr ⟨true, e, m, by simp, fun q => by rw [← new₁, ← he, hm]⟩
    · exact .inl ⟨.inr t, by simp, hf₂ t⟩
  obtain ⟨A, hA₁, hA₂, hA₃⟩ := Region.exists_attachment hP φ old fold meet (f := f)
    (fun i hi => by
      rcases other i hi with ⟨h, hh, m, rfl⟩ | ⟨t, rfl⟩
      exacts [⟨_, same h hh m⟩, ⟨_, hf₂ t⟩])
    (fun o e m ho => by
      cases o
      · cases e
        exacts [⟨_, new₂ m⟩, (ho rfl).elim]
      · exact ⟨_, new₁ e m⟩)
    all
  refine ⟨A, hA₁, hA₂, fun e m q => ?_, fun m q => ?_⟩
  · exact (hA₃ _ _ _ _ (by simp)).trans (new₁ e m q).symm
  · exact (hA₃ _ _ _ _ (by simp)).trans (new₂ m q).symm

end FurtherTheory.GraphHQFT.RibbonGraph.Insertion

end
