/-
The part of the plane where a turn of parallels changes nothing.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CommonPlaces
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnedReading

/-!
# Parallels with and without a turn

Drawn links that run along the same parallels of a plane diagram cross over the same points of the
plane.  If two parallels of one of them turn back, then both links are the same away from the turn,
near all crossings.

## Main results

* `FoamCat.IsParallelPicture.exists_crossingPoint_eq`: the crossings.
* `FoamCat.IsTurnedPicture.exists_commonPart`: the part of the plane away from the turn.
-/

open Diagram Diagram.Layered Filter KhRTwo Set
open scoped Topology

noncomputable section

namespace FoamCat

variable {Z W : Canon.DrawnDiagram}

/-- Where two points of a drawn link lie over each other it crosses. -/
theorem exists_crossingPoint_eq {P Q : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ Z.link.image)
    (hQ : Q ∈ Z.link.image) (h : planePoint Q = planePoint P) (hne : Q ≠ P) :
    ∃ c, Z.drawing.crossingPoint c = planePoint P := by
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hP
  obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hQ
  obtain ⟨x, rfl, k, hk⟩ := (isDoublePoint_iff_strand Z.drawing).1
    (isDoublePoint_iff_exists_ne.2 ⟨j, v, h, hne⟩)
  refine ⟨x.1, ?_⟩
  rw [← shadow_strand, ← shadow_add_int _ _ _ k]
  exact congrArg (Z.link.shadow _) hk.symm

/-- The points of the plane under one arc depend on the points of the link over them. -/
theorem exists_isOver_iff {y : ℝ × ℝ} :
    (∃ q, IsOver Z q y) ↔ ∃! P, P ∈ Z.link.image ∧ planePoint P = y := by
  constructor
  · rintro ⟨q, i, s, rfl, hd, -⟩
    refine ⟨_, ⟨mem_iUnion.2 ⟨i, s, rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨hP, h⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hP
    by_contra hne
    exact hd (isDoublePoint_iff_exists_ne.2 ⟨j, t, h, hne⟩)
  · rintro ⟨P, ⟨hP, rfl⟩, h⟩
    exact exists_isOver hP fun Q hQ hQ' => h Q ⟨hQ, hQ'⟩

variable {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ ε : ℝ}
  {S : StrandParameters T D δ} {z : Fin r → ℝ → ℝ} {m m' : Fin r → ℕ} {lev lev' : Fin r → ℕ → ℝ}

/-- **Drawn links along the same parallels** cross over the same points of the plane. -/
theorem IsParallelPicture.exists_crossingPoint_eq {G G' : Fin r → ℕ → Set ℝ}
    (h : IsParallelPicture Z D z ε δ m lev G) (S : StrandParameters T D δ)
    (h' : IsParallelPicture W D z ε δ m' lev' G')
    (hl : ∀ i, ∀ n < m i, ∃ n' < m' i, lev' i n' = lev i n) (c : Fin Z.diagram.numCrossings) :
    ∃ c', W.drawing.crossingPoint c' = Z.drawing.crossingPoint c := by
  obtain ⟨⟨j, a, b⟩, ⟨p, q, y, y', o, i, i', θ, θ', hj, hy, hy', ha, hb, hθ, hθ', he, hc⟩, -⟩ :=
    h.existsUnique_isMeeting S c
  obtain ⟨k, k', hk, hk', hcr, -⟩ := S.crossing j _ _ _ _ _ hj
  obtain rfl : k = i := Option.some_injective _ (hk.symm.trans hy)
  obtain rfl : k' = i' := Option.some_injective _ (hk'.symm.trans hy')
  obtain ⟨n, hn, e⟩ := hl k _ (laneIndex_lt y.2 ha)
  obtain ⟨n', hn', e'⟩ := hl k' _ (laneIndex_lt y'.2 hb)
  have hP := h'.mem k n hn θ (h'.notMem_of_abs_sub_le hcr hθ.le n)
  have hQ := h'.mem k' n' hn' θ' (h'.notMem_of_abs_sub_le hcr.symm hθ'.le n')
  rw [e] at hP
  rw [e'] at hQ
  obtain ⟨c', hc'⟩ := FoamCat.exists_crossingPoint_eq hP hQ
    (planePoint_ribbonPoint_eq_iff.2 he.symm) fun e => by
      have e : z k' θ' = z k θ := congrArg (fun P : EuclideanSpace ℝ (Fin 3) => P 2) e
      have h₁ := h.grid.height _ _ _ _ hcr θ θ' hθ hθ'
      have h₂ := h.grid.height _ _ _ _ hcr.symm θ' θ hθ' hθ
      rw [e] at h₁ h₂
      rcases (h.height_ne hcr).lt_or_gt with h₃ | h₃
      exacts [lt_irrefl _ (h₁.2 h₃), lt_irrefl _ (h₂.2 h₃)]
  exact ⟨c', hc'.trans hc.symm⟩

/-- **Parallels with and without a turn** are the same over a part of the plane around the
crossings, where the parameters of the strands lie, but for that of the turn. -/
theorem IsTurnedPicture.exists_commonPart {i₀ : Fin r} {g : ℕ} {P₁ : ℕ × ℕ}
    (h : IsTurnedPicture Z D z ε δ m lev i₀ g (S.place P₁))
    (h' : IsParallelPicture W D z ε δ m lev fun _ _ => ∅)
    (hP₁ : ∀ j a b, D.IsCrossingParam i₀ j a b → ∃ a', IsExit S i₀ a' P₁) {up : Bool}
    (hup : (levelWord [] T.layers P₁.1)[P₁.2]? = some (some i₀, up)) :
    ∃ B : Set (ℝ × ℝ), (∀ c, B ∈ 𝓝 (Z.drawing.crossingPoint c)) ∧
      (∀ (j s : ℕ) (i : Fin r) (b : Bool) (n : ℕ), n < m i →
        (levelWord [] T.layers j)[s]? = some (some i, b) → (j, s) ≠ P₁ →
          planePoint (ribbonPoint D z i (lev i n) (S.place (j, s))) ∈ B) ∧
      ∀ y ∈ B, (∃ q, IsOver Z q y) ↔ ∃ q, IsOver W q y := by
  set θ₁ := S.place P₁
  have hδ := h.grid.δ_pos
  have hlev : Icc (lev i₀ (g + 1)) (lev i₀ g) ⊆ {s | |s| ≤ ε} := fun s hs =>
    abs_le.2 ⟨(abs_le.1 (h.abs_le i₀ _ h.lt)).1.trans hs.1,
      hs.2.trans (abs_le.1 (h.abs_le i₀ g (by have := h.lt; omega))).2⟩
  have hclear : ∀ j a b, D.IsCrossingParam i₀ j a b → ∀ θ ∈ Icc (θ₁ - δ / 2) θ₁, δ ≤ |θ - a| := by
    intro j a b hab
    rw [← closure_Ioo (by linarith : θ₁ - δ / 2 < θ₁).ne]
    exact closure_minimal (t := {θ | δ ≤ |θ - a|})
      (fun θ hθ => (h.clear i₀ g θ ⟨rfl, .inl rfl, 0, by simpa using hθ⟩ j a b hab).le)
      (isClosed_le continuous_const (by fun_prop))
  set f : ℝ × ℝ → ℝ × ℝ := fun p => planePoint (ribbonPoint D z i₀ p.1 p.2) with hf
  have hcont : Continuous f := by
    have h := (contDiff_parallel (D.contDiff i₀)).continuous
    have h₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h
    have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h
    exact h₀.prodMk h₁
  have hclosed := ((isCompact_Icc.prod isCompact_Icc).image hcont
    (s := Icc (lev i₀ (g + 1)) (lev i₀ g) ×ˢ Icc (θ₁ - δ / 2) θ₁)).isClosed
  have hgap : ∀ {i : Fin r} {n : ℕ} {s θ : ℝ}, θ ∈ turnGap i₀ g θ₁ δ i n →
      s ∈ Icc (lev i₀ (g + 1)) (lev i₀ g) → planePoint (ribbonPoint D z i s θ) ∈
        f '' (Icc (lev i₀ (g + 1)) (lev i₀ g) ×ˢ Ioo (θ₁ - δ / 2) θ₁) := by
    rintro i n s θ ⟨rfl, -, k, hk⟩ hs
    exact ⟨(s, _), ⟨hs, hk⟩, congrArg planePoint
      (h.ribbonPoint_eq_of_sameParam s ⟨rfl, k, add_sub_cancel_left _ _⟩)⟩
  refine ⟨(f '' (Icc (lev i₀ (g + 1)) (lev i₀ g) ×ˢ Ioo (θ₁ - δ / 2) θ₁))ᶜ, fun c => ?_, ?_, ?_⟩
  · refine mem_of_superset (hclosed.isOpen_compl.mem_nhds ?_)
      (compl_subset_compl.2 (image_mono (prod_mono le_rfl Ioo_subset_Icc_self)))
    rintro ⟨⟨s, θ⟩, ⟨hs, hθ⟩, hc⟩
    have hsingle : IsSingle Z (ribbonPoint D z i₀ s θ) :=
      h.isSingle (hlev hs) fun j a b hab => hclear j a b hab θ hθ
    have hst := fun b => hsingle _ (mem_iUnion.2 ⟨_, _, rfl⟩)
      ((shadow_strand Z.drawing (c, b)).trans hc.symm)
    exact (Z.drawing.higher c).ne' (congrArg (fun P : EuclideanSpace ℝ (Fin 3) => P 2)
      ((hst true).trans (hst false).symm))
  · rintro j s i b n hn hs hne ⟨⟨s', θ⟩, ⟨hs', hθ⟩, he⟩
    have h₁ := h.turnPlace_notMem_turnGap hP₁ hup hs true g
    have h₂ := fun i' a a' => h.le_abs_turnPlace_sub hs true (i' := i') (a := a) (a' := a')
    simp only [turnPlace, if_neg fun h : (j, s) = P₁ ∧ _ => hne h.1] at h₁ h₂
    rcases h.grid.complete _ _ _ _ _ _ (h.abs_le i n hn) (hlev hs')
      (planePoint_ribbonPoint_eq_iff.1 he.symm) with ⟨-, rfl, k, hk⟩ | ⟨a, a', ha, h₃, -⟩
    · exact h₁ ⟨rfl, .inl rfl, -k, by
        push_cast
        rwa [show S.place (j, s) + -k * (2 * Real.pi) = θ by linarith]⟩
    · exact (h₂ _ _ _ ha).not_gt h₃
  · intro y hy
    rw [exists_isOver_iff, exists_isOver_iff]
    refine existsUnique_congr fun P => and_congr_left ?_
    rintro rfl
    constructor <;> intro hP
    · obtain ⟨i, n, hn, s, θ, rfl, rfl | ⟨-, hs, hθ, hθ'⟩⟩ := h.exists_level P hP
      · exact h'.mem i n hn θ (notMem_empty _)
      · obtain rfl : n = g := by
          have h₁ := hθ.2.1
          have h₂ := hθ'.2.1
          omega
        exact absurd (hgap hθ (hθ.1 ▸ hs)) hy
    · obtain ⟨i, n, hn, s, θ, rfl, rfl | ⟨-, -, hθ⟩⟩ := h'.exists_level P hP
      · by_contra hZ
        have hθ : θ ∈ turnGap i₀ g θ₁ δ i n := by_contra fun hθ => hZ (h.mem i n hn θ hθ)
        have hle := (h.lev_lt i₀ g (g + 1) (by omega) h.lt).le
        refine hy (hgap hθ ?_)
        obtain ⟨rfl, rfl | rfl, -⟩ := hθ
        exacts [⟨hle, le_rfl⟩, ⟨le_rfl, hle⟩]
      · exact hθ.1.elim

end FoamCat

end
