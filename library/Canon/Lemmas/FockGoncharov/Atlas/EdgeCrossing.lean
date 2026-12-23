/-
Crossings of sides and gauges from one element for each edge.
-/
import Canon.Lemmas.FockGoncharov.Atlas.Framing

/-!
# Crossings from edges

One element for each oriented edge gives a crossing of each side, the element on the chosen side
and its inverse on the other one.  A gauge for given crossings becomes one for other crossings
when it is changed on the sides that are not chosen.

## Main definitions and statements

* `Surface.IdealTriangulation.edgeCrossing`, `Surface.IdealTriangulation.edgeGauge`.
* `Surface.IdealTriangulation.isGauge_edgeGauge`, `FockGoncharov.isGluedFlags_edgeCrossing`.
-/

open Surface Set
open scoped MatrixGroups

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}
  {G : Type*} [Group G] {σ : E → F × Fin 3}

/-- Of two glued sides one is the chosen side of their edge. -/
theorem eq_or_eq_of_isMate (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) {q q' : F × Fin 3}
    (h : T.IsMate q q') : q = σ (T.side q.1 q.2) ∨ q' = σ (T.side q'.1 q'.2) := by
  rcases T.side_le_two (σ (T.side q.1 q.2)) q q' (hσ _) h.2 with e | e | e
  · exact Or.inl e.symm
  · exact absurd e h.1
  · exact Or.inr (h.2 ▸ e.symm)

variable (T σ)

/-- The crossing of each side for one element on each edge. -/
def edgeCrossing (J : E → G) (q : F × Fin 3) : G :=
  open Classical in if q = σ (T.side q.1 q.2) then J (T.side q.1 q.2) else (J (T.side q.1 q.2))⁻¹

/-- The gauge `η₀` of the elements `J₀` moved to the elements `J`. -/
def edgeGauge (J J₀ : E → G) (η₀ : F → idealTriangle → G) (f : F) (x : idealTriangle) : G :=
  open Classical in
  if h : ∃ k, (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (f, k) ≠ σ (T.side f k) then
    J (T.side f h.choose) * (J₀ (T.side f h.choose))⁻¹ * η₀ f x
  else η₀ f x

variable {T σ} {J J₀ : E → G} {η₀ : F → idealTriangle → G}

/-- The crossing of a chosen side. -/
theorem edgeCrossing_of_eq {q : F × Fin 3} (h : q = σ (T.side q.1 q.2)) :
    T.edgeCrossing σ J q = J (T.side q.1 q.2) :=
  if_pos h

/-- The crossing of a side that is not chosen. -/
theorem edgeCrossing_of_ne {q : F × Fin 3} (h : q ≠ σ (T.side q.1 q.2)) :
    T.edgeCrossing σ J q = (J (T.side q.1 q.2))⁻¹ :=
  if_neg h

/-- The moved gauge on a chosen side. -/
theorem edgeGauge_of_eq {f : F} {k : Fin 3} {x : idealTriangle} (hk : (x : Fin 3 → ℝ) (k + 2) = 0)
    (h : (f, k) = σ (T.side f k)) : T.edgeGauge σ J J₀ η₀ f x = η₀ f x :=
  dif_neg fun ⟨_, hl, hne⟩ => hne (side_unique x.2 hl hk ▸ h)

/-- The moved gauge on a side that is not chosen. -/
theorem edgeGauge_of_ne {f : F} {k : Fin 3} {x : idealTriangle} (hk : (x : Fin 3 → ℝ) (k + 2) = 0)
    (h : (f, k) ≠ σ (T.side f k)) :
    T.edgeGauge σ J J₀ η₀ f x = J (T.side f k) * (J₀ (T.side f k))⁻¹ * η₀ f x := by
  have he : ∃ l, (x : Fin 3 → ℝ) (l + 2) = 0 ∧ (f, l) ≠ σ (T.side f l) := ⟨k, hk, h⟩
  rw [edgeGauge, dif_pos he, side_unique x.2 he.choose_spec.1 hk]

/-- The moved gauge in the interior of a face. -/
theorem edgeGauge_of_pos {f : F} {x : idealTriangle} (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) :
    T.edgeGauge σ J J₀ η₀ f x = η₀ f x :=
  dif_neg fun ⟨k, hk, _⟩ => (hx (k + 2)).ne' hk

/-- **The moved gauge is one for the new crossings.** -/
theorem isGauge_edgeGauge (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    (hη₀ : T.IsGauge (T.edgeCrossing σ J₀) η₀) :
    T.IsGauge (T.edgeCrossing σ J) (T.edgeGauge σ J J₀ η₀) := by
  intro f g k l x y hq hx hy hxy
  have e : T.side g l = T.side f k := hq.2.symm
  have h0 := hη₀ hq hx hy hxy
  rcases eq_or_eq_of_isMate hσ hq with h | h
  · have hne : (g, l) ≠ σ (T.side g l) := fun h' => hq.1 (by rw [h', e]; exact h)
    rw [edgeCrossing_of_eq h] at h0
    rw [edgeCrossing_of_eq h, edgeGauge_of_eq hx h, edgeGauge_of_ne hy hne, h0, e, mul_assoc,
      inv_mul_cancel_left]
  · have hne : (f, k) ≠ σ (T.side f k) := fun h' => hq.1 (by rw [h', ← e]; exact h.symm)
    rw [edgeCrossing_of_ne hne] at h0
    rw [edgeCrossing_of_ne hne, edgeGauge_of_ne hx hne, edgeGauge_of_eq hy h, h0, mul_assoc,
      inv_mul_cancel_left]

/-- The constant gauge of trivial crossings. -/
theorem isGauge_one : T.IsGauge (T.edgeCrossing σ (1 : E → G)) fun _ _ => 1 := by
  intro f g k l x y _ _ _ _
  unfold edgeCrossing
  split_ifs <;> simp

end Surface.IdealTriangulation

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}

/-- Elements on edges that carry the flags across the chosen sides glue the flags. -/
theorem isGluedFlags_edgeCrossing (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    {J : E → PGL(m, K)} {G : F → Fin 3 → Flag K m}
    (hJ : ∀ e g l, T.IsMate (σ e) (g, l) → J e • G (σ e).1 (σ e).2 = G g (l + 1) ∧
      J e • G (σ e).1 ((σ e).2 + 1) = G g l) :
    IsGluedFlags T (T.edgeCrossing σ J) G := by
  intro f g k l hq
  rcases IdealTriangulation.eq_or_eq_of_isMate hσ hq with h | h
  · have h1 := hJ (T.side f k) g l (h ▸ hq)
    rw [← h] at h1
    rw [IdealTriangulation.edgeCrossing_of_eq h]
    exact h1
  · have hne : (f, k) ≠ σ (T.side f k) := fun h' => hq.1 (by
      rw [h', show T.side f k = T.side g l from hq.2]; exact h.symm)
    have h1 := hJ (T.side g l) f k (h ▸ hq.symm)
    rw [← h] at h1
    rw [IdealTriangulation.edgeCrossing_of_ne hne, inv_smul_eq_iff, inv_smul_eq_iff]
    show G f k = J (T.side f k) • _ ∧ G f (k + 1) = J (T.side f k) • _
    rw [show T.side f k = T.side g l from hq.2]
    exact ⟨h1.2.symm, h1.1.symm⟩

/-- A system of generic glued flags has coordinates. -/
theorem exists_hasCoordinates_gluedSystem [CompactSpace M] [T2Space M]
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (hmate : ∀ q, ∃ q', T.IsMate q q')
    {A : F × Fin 3 → PGL(m, K)} {η : F → idealTriangle → PGL(m, K)}
    {G : F → Fin 3 → Flag K m} (hη : T.IsGauge A η) (hG : IsGluedFlags T A G)
    (hc : ∀ f, η f triangleCentre = 1) (hgen : ∀ f, IsGenericTriple (G f)) :
    ∃ x, HasCoordinates T σ (gluedSystem hη hG hσ) x := by
  choose mate hmate using hmate
  let Γ : F × Fin 3 → Fin 3 → Flag K m := fun q i =>
    (η q.1 (triangleMid q.2))⁻¹ • G q.1 (q.2 + i)
  refine ⟨Sum.elim (fun p => vertexCoordinate (G p.1) p.2) fun p =>
    edgeCoordinate ![Γ (σ p.1) 0, Γ (mate (σ p.1)) 2, Γ (σ p.1) 1, Γ (σ p.1) 2] p.2,
    fun f => ⟨G f, fun i => ?_, hgen f, fun a => rfl⟩, fun e => ?_⟩
  · simpa [hc] using isCornerFlag_gluedSystem hη hG hσ f i triangleCentre
  refine ⟨hσ e, (mate (σ e)).1, (mate (σ e)).2, (hmate (σ e)).2.symm.trans (hσ e),
    (hmate (σ e)).1.symm,
    ![Γ (σ e) 0, Γ (mate (σ e)) 2, Γ (σ e) 1, Γ (σ e) 2], ?_, ?_, ?_, ?_, fun a => rfl⟩
  · simpa [Γ] using isCornerFlag_gluedSystem hη hG hσ (σ e).1 (σ e).2 (triangleMid (σ e).2)
  all_goals exact isCornerFlag_gluedSystem hη hG hσ _ _ _

end FockGoncharov
