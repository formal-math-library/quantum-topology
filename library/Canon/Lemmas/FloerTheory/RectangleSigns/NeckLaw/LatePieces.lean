/-
Gauges of two sections along joined chart families that vanish late, joined in the neck.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.EvalFraming
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedGauge
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.NeckGauge

/-!
# Late pieces

Two sections along joined chart families that vanish late, for settled families over triangles of
the two triples of a framed quadruple, have gauges that stand still with one value at the common
end, the second shifted by the turn of the first and with the same signs.

## Main results

* `FloerTheory.RectangleSigns.isTriangleStatic_scaled_cornerStill`: moved to the complex family a
  late representative stands still.
* `FloerTheory.RectangleSigns.exists_gauged_pieces`: the gauges.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.GLUB (fibreDeriv)
open FloerAnalysis.Punctured (moveTime)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip cornerPoint IsOverTriangle IsTriangleStatic
  cornerRep triangleOperator triangleSections triangleTargets triangleForms)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]

section Static

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Ta Tb Tc : Set X}
  {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' N : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ}
  {ψ : FloerAnalysis.TriangleClass Ta Tb Tc x y v}

/-- **Moved to the complex family the representative of a late section stands still** with the
frame of the mixed abscissa at the middle vertex, whatever the family at the three ends. -/
theorem isTriangleStatic_scaled_cornerStill (hK : IsSettledTriangleFamily Ta Tb Tc K)
    (hc : IsTriangleChart Ta Tb Tc x y v Φ Ψ V W ρ R)
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hN : 1 ≤ N) (hRN : R < N)
    (hf : ∀ q ∈ FloerAnalysis.triangleStrip, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → f q = 0)
    (hr : IsOverTriangle (triangleRep Φ K f) K ψ) :
    IsTriangleStatic (scaledTriangleRep (cornerStill (triangleRep Φ K f) K N) K 0)
      (FarFloer.Signs.scaledFamily 0 K) (complexPath d X) (complexPath d X) (complexPath d X)
      (N + 4) := by
  set r := triangleRep Φ K f
  set q := cornerStill r K N
  have hR := hc.time_nonneg
  have hflat := isCornerFlat_triangleRep hc hab hN hRN fun a ha => hf a ha.1 (.inr ha.2.le)
  have h0 := hK.isOverTriangle_scaled (isOverTriangle_cornerStill hr hflat)
    (left_mem_Icc.2 zero_le_one)
  refine ⟨by linarith, fun s hs t ht => ?_⟩
  have hstrip : ∀ a : ℝ, ((s, a) : ℝ × ℝ) ∈ HeegaardFloer.strip := fun a => ⟨hs, mem_univ _⟩
  have hJ : ∀ a : ℝ × ℝ, FarFloer.Signs.scaledFamily 0 K (stripPoint a) = complexPath d X s :=
    fun a => funext fun b => Scaling.scaleToI_zero _
  -- at the two ends of the strip
  have hend : ∀ (σ : ℤˣ) (z : X),
      (∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → R < ((σ : ℤ) : ℝ) * p.2 → Φ (p, 0) = z) →
      ∀ a b : ℝ, N + 4 ≤ ((σ : ℤ) : ℝ) * a → N + 4 ≤ ((σ : ℤ) : ℝ) * b →
      (scaledTriangleRep q K 0).map (s, a) = (scaledTriangleRep q K 0).map (s, b) ∧
        (scaledTriangleRep q K 0).frame (s, a) = (scaledTriangleRep q K 0).frame (s, b) ∧
        (scaledTriangleRep q K 0).potential (s, a) =
          (scaledTriangleRep q K 0).potential (s, b) := by
    intro σ z hz a b ha hb
    have habs : ∀ u : ℝ, N ≤ ((σ : ℤ) : ℝ) * u → N ≤ |u| := fun u hu => hu.trans <| by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    have hz0 : ∀ u ∈ HeegaardFloer.strip, N ≤ ((σ : ℤ) : ℝ) * u.2 → f u = 0 := fun u hu huN =>
      hf u ⟨hu, fun h => by
        rw [mem_singleton_iff.1 h, Prod.snd_zero] at huN
        linarith⟩ (.inl (habs _ huN))
    have hval : ∀ u : ℝ, N + 4 ≤ ((σ : ℤ) : ℝ) * u →
        (scaledTriangleRep q K 0).map (s, u) = r.map (s, u) ∧
          (scaledTriangleRep q K 0).frame (s, u) = r.frame (s, u) ∧
          (scaledTriangleRep q K 0).potential (s, u) = r.potential (s, u) := fun u hu => by
      have hu1 : N ≤ |((s, u) : ℝ × ℝ).2| := habs u (by linarith)
      obtain ⟨m, e₁, -, e₂⟩ := cornerStill_of_notMem (r := r) (K := K) (N := N) (p := (s, u))
        fun h => by linarith [(cornerZone_subset hN h).2]
      exact ⟨m, e₁, (scaledTriangleRep_potential_of_le
        (neg_one_le_snd_cornerCoordinate (by linarith))).trans e₂⟩
    obtain ⟨m₁, f₁, p₁⟩ := hval a ha
    obtain ⟨m₂, f₂, p₂⟩ := hval b hb
    obtain ⟨a₁, a₂, a₃⟩ := triangleRep_late hc hab hN hRN hz hz0 (hstrip a)
      (show N < ((σ : ℤ) : ℝ) * a by linarith) (c := b) (by linarith)
    obtain ⟨b₁, b₂, b₃⟩ := triangleRep_late hc hab hN hRN hz hz0 (hstrip b)
      (show N < ((σ : ℤ) : ℝ) * b by linarith) (c := b) (by linarith)
    exact ⟨(m₁.trans a₁).trans (m₂.trans b₁).symm, (f₁.trans a₂).trans (f₂.trans b₂).symm,
      (p₁.trans a₃).trans (p₂.trans b₃).symm⟩
  obtain ⟨l₁, l₂, l₃⟩ := hend (-1) x (fun a ha h => hc.zero_neg a ha (by simp at h; linarith))
    t (-(N + 4)) (by simp; linarith) (by simp)
  obtain ⟨r₁, r₂, r₃⟩ := hend 1 v (fun a ha h => hc.zero_pos a ha (by simpa using h))
    (-t) (N + 4) (by simp; linarith) (by simp)
  -- at the middle vertex
  have hmk : ∀ (r : StripRep d X) (L : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X),
      ((cornerRep r L).map = r.map ∘ cornerPoint ∧ (cornerRep r L).frame = r.frame ∘ cornerPoint) ∧
        (scaledTriangleRep r L 0).map = r.map ∧ (scaledTriangleRep r L 0).frame = r.frame :=
    fun _ _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  have hcorner : ∀ u ≤ -(N + 4),
      (cornerRep (scaledTriangleRep q K 0) (FarFloer.Signs.scaledFamily 0 K)).map (s, u) =
          (cornerRep q K).map (s, u) ∧
        (cornerRep (scaledTriangleRep q K 0) (FarFloer.Signs.scaledFamily 0 K)).frame (s, u) =
          (cornerRep q K).frame (s, u) ∧
        (cornerRep (scaledTriangleRep q K 0) (FarFloer.Signs.scaledFamily 0 K)).potential (s, u) =
          (cornerRep q K).potential (s, u) := fun u hu => by
    have hp := (cornerPoint_mem (hstrip u) (show u < 0 by linarith)).1
    refine ⟨by rw [(hmk _ _).1.1, (hmk _ _).1.1, (hmk q K).2.1],
      by rw [(hmk _ _).1.2, (hmk _ _).1.2, (hmk q K).2.2],
      cornerRep_scaledTriangleRep_potential (hstrip u) (show u ≤ -2 by linarith) ?_⟩
    rw [show FarFloer.ContactIndependence.frameStructure q (FarFloer.Signs.scaledFamily 0 K) _ =
      FloerAnalysis.Orientation.frameStructure (scaledTriangleRep q K 0) _ from
        (isComplexFamily_scaledFamily_zero K).frameStructure_eq (r := scaledTriangleRep q K 0) hp]
    exact triangleStructure_mul_self h0 hp
  obtain ⟨c₁, c₂, c₃⟩ := cornerStill_static hflat (isFramedOn_triangle hr) (hstrip t)
    (show t ≤ -(N + 4) from ht)
  obtain ⟨d₁, d₂, d₃⟩ := cornerStill_static hflat (isFramedOn_triangle hr) (hstrip (-(N + 4)))
    (show -(N + 4) ≤ -(N + 4) from le_rfl)
  obtain ⟨s₁, s₂, s₃⟩ := hcorner t ht
  obtain ⟨t₁, t₂, t₃⟩ := hcorner (-(N + 4)) le_rfl
  exact ⟨⟨l₁, l₂, l₃, hJ _⟩, ⟨r₁, r₂, r₃, hJ _⟩, (s₁.trans c₁).trans (t₁.trans d₁).symm,
    (s₂.trans c₂).trans (t₂.trans d₂).symm, (s₃.trans c₃).trans (t₃.trans d₃).symm, hJ _⟩

end Static

variable {Ta Tb Tc Td : Set X} {x y w z v : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  (h : IsJoinedPair Ta Tb Tc Td x y w z v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R)
include h

/-- High up the first chart family has the fibre derivatives of the second low down. -/
theorem fibreDeriv_joined {s c : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hc : R < c) :
    fibreDeriv Φ₁ ((s, c), (0 : Fin d → ℂ)) = fibreDeriv Φ₂ ((s, -c), 0) := by
  have hR := h.fst.time_nonneg
  have hmem : ∀ a : ℝ, a ≠ 0 → ((s, a) : ℝ × ℝ) ∈ FloerAnalysis.triangleStrip :=
    fun a ha => ⟨⟨hs, mem_univ _⟩, fun e => ha (congrArg Prod.snd (mem_singleton_iff.1 e))⟩
  have hm : moveTime (2 * c) ((s, c) : ℝ × ℝ) = (s, -c) := by
    simp only [moveTime]; ring_nf
  have h0 := mem_ball_self (x := (0 : Fin d → ℂ)) h.fst.radius_pos
  rw [← (glueTop_eq_left (T := c) h (hmem c (by linarith)) (show c < 2 * c - R by linarith) h0).2,
    (glueTop_eq_right (T := c) h (hm.symm ▸ hmem (-c) (by linarith)) (show R < c from hc) h0).2,
    hm]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {F : FramedQuadruple (d := d) Ta Tb Tc Td}
  {K₁ K₂ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {R₁ R₂ : ℝ}
  {ψ₁ : FloerAnalysis.TriangleClass Ta Tb Tc x y w}
  {ψ₂ : FloerAnalysis.TriangleClass Ta Tc Td w z v}
  {f₁ f₂ : ℝ × ℝ → Fin d → ℂ} {N : ℝ}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **Gauges of late pieces.** There are gauges that stand still with one value at the common end,
the second shifted by the turn of the first with the same signs, and with the sections they are
joined there. -/
theorem exists_gauged_pieces (hsgn : IsTriangleSignSystem s sgn) (hF : F.ExtendsLocally)
    (hK₁ : IsSettledTriangleFamily Ta Tb Tc K₁) (hK₂ : IsSettledTriangleFamily Ta Tc Td K₂)
    (hc₁ : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R₁
      (triangleLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K₁)
      (triangleZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => K₁))
    (hc₂ : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R₂
      (triangleLead Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K₂)
      (triangleZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => K₂))
    (hr₁ : IsOverTriangle (triangleRep Φ₁ K₁ f₁) K₁ ψ₁)
    (hr₂ : IsOverTriangle (triangleRep Φ₂ K₂ f₂) K₂ ψ₂) (hN : 1 ≤ N) (hRN : R < N)
    (hzero : ∀ p ∈ FloerAnalysis.triangleStrip, (N ≤ |p.2| ∨ (cornerCoord p).2 ≤ -N) →
      f₁ p = 0 ∧ f₂ p = 0) :
    ∃ (k₁ k₂ : ℤ) (G₁ G₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (S : ℝ), R + 1 ≤ S ∧
      IsTriangleGauge F.abc (scaledTriangleRep (triangleRep Φ₁ K₁ f₁) K₁ 0) x y w k₁ G₁ ∧
      IsTriangleGauge (F.acd.turnFirst k₁) (scaledTriangleRep (triangleRep Φ₂ K₂ f₂) K₂ 0)
        w z v k₂ G₂ ∧
      IsJoinedBeyond S f₁ f₂ ∧ IsJoinedBeyond S G₁ G₂ ∧
      ∀ b : StripBorder d, b.IsFraming (triangleOperator (triangleRep Φ₂ K₂ f₂) K₂)
          (triangleSections d) (triangleTargets d) (triangleForms d) →
        triangleOrientationSign sgn (F.acd.turnFirst k₁) w z v K₂ (triangleRep Φ₂ K₂ f₂) b =
          triangleOrientationSign sgn F.acd w z v K₂ (triangleRep Φ₂ K₂ f₂) b := by
  have hR := h.fst.time_nonneg
  have hflat₁ := isCornerFlat_triangleRep h.fst hc₁ hN hRN
    fun q hq => (hzero q hq.1 (.inr hq.2.le)).1
  have hflat₂ := isCornerFlat_triangleRep h.snd hc₂ hN hRN
    fun q hq => (hzero q hq.1 (.inr hq.2.le)).2
  have hst₁ := isTriangleStatic_scaled_cornerStill hK₁ h.fst hc₁ hN hRN
    (fun q hq hl => (hzero q hq hl).1) hr₁
  have hst₂ := isTriangleStatic_scaled_cornerStill hK₂ h.snd hc₂ hN hRN
    (fun q hq hl => (hzero q hq hl).2) hr₂
  obtain ⟨k₁, G₁, R₁', hG₁, hGs₁⟩ := exists_endStatic_gauge hF.1 hK₁ hr₁ hflat₁ hst₁
  obtain ⟨k, G, R₂', hG, hGs⟩ := exists_endStatic_gauge hF.2.1 hK₂ hr₂ hflat₂ hst₂
  obtain ⟨G₂, hG₂, hGs₂, hsign⟩ := exists_turned_gauge hsgn hF.2.1 hK₂ hr₂ hG hGs k₁
  set S := max (max R₁' (max R₂' 1)) (N + 5)
  have hS₀ : N + 5 ≤ S := le_max_right _ _
  have hR₁' : R₁' ≤ S := (le_max_left _ _).trans (le_max_left _ _)
  have hR₂' : max R₂' 1 ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  -- the representatives at the common end
  have hline : ∀ a ∈ Icc (0 : ℝ) 1, fibreDeriv Φ₁ ((a, S), (0 : Fin d → ℂ)) =
      fibreDeriv Φ₂ ((a, -S), 0) := fun a ha => fibreDeriv_joined h ha (by linarith)
  have hmem : ∀ q : ℝ × ℝ, q ∈ HeegaardFloer.strip → N ≤ |q.2| →
      q ∈ FloerAnalysis.triangleStrip := fun q hq hqN => ⟨hq, fun e => by
    rw [mem_singleton_iff.1 e, Prod.snd_zero, abs_zero] at hqN
    linarith⟩
  have hlate₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, S ≤ t → (triangleRep Φ₁ K₁ f₁).map (s, t) = w ∧
      (triangleRep Φ₁ K₁ f₁).frame (s, t) = fibreDeriv Φ₁ ((s, S), 0) := fun s hs t ht =>
    (triangleRep_late (σ := 1) (p := (s, t)) h.fst hc₁ hN hRN
      (fun p hp hp' => h.fst.zero_pos _ hp (by simpa using hp'))
      (fun q hq hqN => (hzero q (hmem q hq (le_trans (by simpa using hqN) (le_abs_self _)))
        (Or.inl (le_trans (by simpa using hqN) (le_abs_self _)))).1)
      ⟨hs, mem_univ _⟩ (by simp; linarith) (by simp; linarith)).imp_right And.left
  have hlate₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, t ≤ -S → (triangleRep Φ₂ K₂ f₂).map (s, t) = w ∧
      (triangleRep Φ₂ K₂ f₂).frame (s, t) = fibreDeriv Φ₁ ((s, S), 0) := fun s hs t ht => by
    obtain ⟨a₁, a₂, -⟩ := triangleRep_late (K := K₂) (f := f₂) (σ := -1) (c := -S) (p := (s, t))
      h.snd hc₂ hN hRN (z := w)
      (fun p hp hp' => h.snd.zero_neg _ hp (by simp at hp'; linarith))
      (fun q hq hqN => (hzero q (hmem q hq (le_trans (by simpa using hqN) (neg_le_abs _)))
        (Or.inl (le_trans (by simpa using hqN) (neg_le_abs _)))).2)
      ⟨hs, mem_univ _⟩ (by simp; linarith) (by simp; linarith)
    exact ⟨a₁, a₂.trans (hline s hs).symm⟩
  have hw : (F.acd.turnFirst k₁).ab.frameβ w = F.abc.ac.frameβ w := by
    show F.acd.ab.frameβ w = _
    rw [F.ac_eq]
  have hφ : (F.acd.turnFirst k₁).ab.angle w = shiftEnd k₁ (F.abc.ac.angle w) := by
    show shiftEnd k₁ (F.acd.ab.angle w) = _
    rw [F.ac_eq]
  have hS0 : 0 < S := by linarith
  refine ⟨k₁, k + k₁, G₁, G₂, S, by linarith, hG₁, hG₂, fun a ha t t' ht ht' => ?_,
    isJoinedBeyond_gauges hK₁ hK₂ hr₁ hr₂ hG₁ hG₂ hw hφ
      hS0 (hGs₁.mono hR₁') (hGs₂.mono hR₂')
      (fun a ha t ht => ⟨(hlate₁ a ha t ht).1.trans (hlate₁ a ha S le_rfl).1.symm,
        (hlate₁ a ha t ht).2.trans (hlate₁ a ha S le_rfl).2.symm⟩)
      fun a ha t ht => ⟨(hlate₂ a ha t ht).1.trans (hlate₁ a ha S le_rfl).1.symm,
        (hlate₂ a ha t ht).2.trans (hlate₁ a ha S le_rfl).2.symm⟩, hsign⟩
  have hz : ∀ u : ℝ, N ≤ |u| → f₁ (a, u) = 0 ∧ f₂ (a, u) = 0 := fun u hu =>
    hzero _ (hmem _ ⟨ha, mem_univ _⟩ hu) (Or.inl hu)
  rw [(hz t (le_trans (by linarith) (le_abs_self t))).1,
    (hz S (le_trans (by linarith) (le_abs_self S))).1,
    (hz t' (le_trans (by linarith) (neg_le_abs t'))).2]
  exact ⟨rfl, rfl⟩

end FloerTheory.RectangleSigns

end
