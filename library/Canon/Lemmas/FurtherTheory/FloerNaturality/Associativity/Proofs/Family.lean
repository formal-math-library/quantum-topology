/-
A family over rectangles whose bounded rectangles count the associativity of triangle counts.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.Ends
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.SURG.Plus.RectangleEnds
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.SURG.Plus.WeightedRectangles
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.SURG.Plus.WeightedSums

/-!
# Rectangles for a bound at the marked points

For regular paths and four regular families over triangles the plumbed family, perturbed between a
small and a large height, is regular at the classes of index at most zero that wind at most `β`
times about each marked point.  No admissibility is needed, as such rectangles have bounded energy.
So finitely many rigid rectangles are bounded by `β`, and over each class of index zero bounded by
`β` the broken configurations are evenly many when they are finitely many (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 8.16).

## Main definitions

* `Associativity.HasBoundedRectangles`: such families.

## Main results

* `Associativity.exists_hasBoundedRectangles`: their existence.
-/

open Complex Set Metric Filter Topology HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

/-- The rigid rectangles of the family are nowhere negative off the circles, finitely many are
bounded by `β`, and over a class of index zero bounded by `β` the broken configurations are evenly
many when they are finitely many. -/
structure HasBoundedRectangles (i j l o : Fin N) (J₁ J₂ J₃ J₄ : D.PathOn)
    (K₁ K₂ K₃ K₄ : D.FamilyOn) (β : ℕ) (Jr : RectangleFields D.Surface D.d) : Prop where
  /-- The rigid rectangles are not negative. -/
  nonneg : ∀ x y z v
    (t : Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v),
    ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, HasRectangleWinding q t.1.1 k → 0 ≤ k
  /-- Finitely many are bounded. -/
  finite : ∀ x y z v,
    {t : Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v |
      WindsUpTo Δ β t.1.1}.Finite
  /-- The configurations are evenly many. -/
  even : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) (k : D.RectClass x y z v),
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0 →
    WindsUpTo Δ β k →
    Finite {t // Weighted.rectangleGlue' (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      J₁ J₂ J₃ J₄ K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k} →
    (Nat.card {t // Weighted.rectangleGlue' (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      J₁ J₂ J₃ J₄ K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k} :
      ZMod 2) = 0

variable {i j l o : Fin N}

/-- The configurations over a class with ends are evenly many when they are finitely many. -/
theorem natCast_card_rectangleGlue (hij : i < j) (hjl : j < l) (hlo : l < o)
    {J : Fin N → Fin N → D.PathOn} {Jr : RectangleFields D.Surface D.d} {K₁ K₂ K₃ K₄ : D.FamilyOn}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} {he : IsEmbedding e}
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    {k : D.RectClass x y z v}
    (h : D.HasEndsOver he (D.indexSelection' i j l o) J Jr K₁ K₂ K₃ K₄ k)
    [hfin : Finite {t // Weighted.rectangleGlue' (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k}] :
    (Nat.card {t // Weighted.rectangleGlue' (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k} :
      ZMod 2) = 0 := by
  have inl : ∀ {A B : Type} {P : A ⊕ B → Prop}, Finite {t // P t} → Finite {a // P (.inl a)} :=
    fun {A B P} h => Finite.of_injective (fun a : {a // P (.inl a)} => (⟨_, a.2⟩ : {t // P t}))
      fun a b hab => Subtype.ext (Sum.inl_injective (congrArg Subtype.val hab))
  have inr : ∀ {A B : Type} {P : A ⊕ B → Prop}, Finite {t // P t} → Finite {a // P (.inr a)} :=
    fun {A B P} h => Finite.of_injective (fun a : {a // P (.inr a)} => (⟨_, a.2⟩ : {t // P t}))
      fun a b hab => Subtype.ext (Sum.inr_injective (congrArg Subtype.val hab))
  have g₅ := inl hfin
  have g₄ := inl g₅
  have g₃ := inl g₄
  have g₂ := inl g₃
  have f₁ := inl g₂
  have f₂ := inr g₂
  dsimp only [Weighted.rectangleGlue'] at f₁ f₂
  have f₃ : Finite {t : Σ x' : D.Generator i j,
      D.SelectedDiscs (D.indexSelection' i j l o).disc₁ (J i j) x x' ×
        Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x' y z v //
      spliceRectangleFirst t.2.1.1.1 t.2.2.1.1 = k} := inr g₃
  have f₄ : Finite {t : Σ y' : D.Generator j l,
      D.SelectedDiscs (D.indexSelection' i j l o).disc₂ (J j l) y y' ×
        Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y' z v //
      spliceRectangleSecond t.2.1.1.1 t.2.2.1.1 = k} := inr g₄
  have f₅ : Finite {t : Σ z' : D.Generator l o,
      D.SelectedDiscs (D.indexSelection' i j l o).disc₃ (J l o) z z' ×
        Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z' v //
      spliceRectangleThird t.2.1.1.1 t.2.2.1.1 = k} := inr g₅
  have f₆ : Finite {t : Σ v' : D.Generator i o,
      Weighted.Rectangle' (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v' ×
        D.SelectedDiscs (D.indexSelection' i j l o).disc₄ (J i o) v' v //
      spliceRectangleLast t.2.1.1.1 t.2.2.1.1 = k} := inr hfin
  refine Eq.trans ?_ (D.natCast_card_ends_eq_zero hij hjl hlo h)
  rw [(finite_and_natCast_card_subtype_sum' g₅ f₆).2,
    (finite_and_natCast_card_subtype_sum' g₄ f₅).2,
    (finite_and_natCast_card_subtype_sum' g₃ f₄).2, (finite_and_natCast_card_subtype_sum' g₂ f₃).2,
    (finite_and_natCast_card_subtype_sum' f₁ f₂).2]
  rfl

/-- **A family for the bound `β`.**  For regular paths and four regular families over triangles
some family over rectangles has finitely many rigid rectangles bounded by `β` and evenly many
configurations over the bounded classes. -/
theorem exists_hasBoundedRectangles {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    [Subsingleton (Fin D.k)] (m : Fin D.k) {J : Fin N → Fin N → D.PathOn}
    (hpath : ∀ a b (h : a < b), Δ.IsRegularPath p a b h.ne (J a b))
    (hij : i < j) (hjl : j < l) (hlo : l < o) {K₁ K₂ K₃ K₄ : D.FamilyOn}
    (hK₁ : Δ.IsRegularFamily p J i j l K₁) (hK₂ : Δ.IsRegularFamily p J i l o K₂)
    (hK₃ : Δ.IsRegularFamily p J j l o K₃) (hK₄ : Δ.IsRegularFamily p J i j o K₄) (β : ℕ) :
    ∃ Jr, HasBoundedRectangles Δ i j l o (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ β Jr := by
  -- only the paths between increasing families matter
  wlog hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b)
    generalizing J
  · have hil := hij.trans hjl
    have hjo := hjl.trans hlo
    have hio := hil.trans hlo
    have e : ∀ a b, a < b → (if a < b then J a b else J i j) = J a b := fun a b h => if_pos h
    have h := this (J := fun a b => if a < b then J a b else J i j)
      (fun a b h => (e a b h).symm ▸ hpath a b h)
      (by simpa only [MultiAnalyticData.IsRegularFamily, e i j hij, e j l hjl, e i l hil] using hK₁)
      (by simpa only [MultiAnalyticData.IsRegularFamily, e i l hil, e l o hlo, e i o hio] using hK₂)
      (by simpa only [MultiAnalyticData.IsRegularFamily, e j l hjl, e l o hlo, e j o hjo] using hK₃)
      (by simpa only [MultiAnalyticData.IsRegularFamily, e i j hij, e j o hjo, e i o hio] using hK₄)
      fun a b => by
        split_ifs with h
        exacts [(hpath a b h).path, (hpath i j hij).path]
    simpa only [e i j hij, e j l hjl, e l o hlo, e i o hio] using h
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hpos : ∀ a b, a < b → D.HasPositiveIndex a b (J a b) := fun a b h =>
    (hpath a b h).hasPositiveIndex hp hp'
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨T, hT, g₁, g₂, g₃, g₄, J₀, σ, lo, hi, hlo0, -, hhi, hJ₀, hsmall, hlarge⟩ :=
    Δ.exists_plumbedFamily hJ hK₁.2 hK₂.2 hK₃.2 hK₄.2
  have hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (![J i j, J j l, J l o, J i o] m) := fun m => by fin_cases m <;> exact hJ _ _
  have hcoef := Δ.hasRectangleCoefficients hij.ne hjl.ne hlo.ne ![J i j, J j l, J l o, J i o]
    ![fun _ => 0, fun _ => 0, σ, fun _ => 0]
  have hcoef' := Δ.hasRectangleCoefficients hjl.ne hlo.ne hio.ne'
    (turnedPaths ![J i j, J j l, J l o, J i o])
    (turnedShifts ![fun _ => 0, fun _ => 0, σ, fun _ => 0])
  obtain ⟨hVo, hdiag, -, hg⟩ := Δ.data_conditions
  have hlarge₀ : ∀ S > hi / 2, ∀ z, (2 * S, z) ∈ rectangleDomain →
      J₀ (2 * S, z) = rectangleFamily S K₁ K₂ z := fun S hS z hz => by
    simpa using (hlarge (2 * S) (by linarith)).2 z hz
  have hsmall₀ : ∀ h, 0 < h → h ≤ lo → ∀ z, (h, z) ∈ rectangleDomain →
      J₀ (h, z) = flippedFamily h K₃ K₄ z := fun h h0 hh => (hsmall h h0 hh).2.2
  obtain ⟨C₀, hC₀⟩ := exists_isTamedField_rectangleFamily (G := G) hdiag hg hJ₀ hP hVo (hJ i l)
    (hJ j o) (hJ i j) (hJ j l) (hJ l o) (hJ i o) g₁ g₂ g₃ g₄ hlo0 hhi
    (fun h h0 hh => ⟨(hsmall h h0 hh).1, (hsmall h h0 hh).2.2⟩) fun h hh => (hlarge h hh).2
  obtain ⟨E₀, hE₀⟩ := exists_energy_bound Δ G hij.ne hjl.ne hlo.ne hio.ne hJ₀ hP hC₀ β
  obtain ⟨H, hH⟩ := exists_height_isRegularRectangle Δ G hp hp' m hJ hpos hJ₀ he hE₀ hij hjl hlo
    g₁ g₂ hK₁.1 hK₂.1 hlarge₀
  obtain ⟨L, hL0, hL⟩ := exists_height_isRegularRectangle_turned Δ G hp hp' m hJ hpos hJ₀ he hE₀
    hij hjl hlo hlo0 g₃ g₄ hK₃.1 hK₄.1 hsmall₀
  set a := min lo L with hadef
  set b := max (max hi H) a + 1 with hbdef
  have ha : 0 < a := lt_min hlo0 hL0
  have hab : a < b := by linarith [le_max_right (max hi H) a]
  have hbH : H ≤ b := by linarith [le_max_left (max hi H) a, le_max_right hi H]
  have hbhi : hi ≤ b := by linarith [le_max_left (max hi H) a, le_max_left hi H]
  obtain ⟨J', hJ'⟩ := Δ.exists_perturbation_isRegularInFrames hij.ne hjl.ne hlo.ne hio.ne hil.ne
    hp hp' hjo.ne hP hJ₀ ha hab.le
  set Jr := extendFamily J₀ J'.1
  have hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric ![J i j, J j l, J l o, J i o] σ Jr :=
    isRectangleFamily_extendFamily hJ₀ ha J'
  obtain ⟨C, htame⟩ := exists_isTamedField_extendFamily (G := G) hg hdiag hVo hJ₀ hP (hJ i l)
    (hJ j o) g₁ g₂ g₃ g₄ hlo0 hhi (fun h h0 hh => ⟨(hsmall h h0 hh).1, (hsmall h h0 hh).2.2⟩)
    (fun h hh => (hlarge h hh).2) ha J'
  obtain ⟨E, hE⟩ := exists_energy_bound Δ G hij.ne hjl.ne hlo.ne hio.ne hJr hP htame β
  -- below `a`, in the band and from `b` on
  have hall : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), WindsUpTo Δ β R → ∀ μ, μ ≤ 0 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, (q.1 ∈ Ioo a b ∨ μ = 0) ∧
        ((1 / 5 ≤ q.1 ∧
            IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr q) ∨
          IsRegularRectangle (D.curve j) (D.curve l) (D.curve o) (D.curve i) p (turnedFamily Jr)
            (turnPair q)) := by
    intro x y z v R hR μ hμ hi' q hq
    have hq0 : 0 < q.1 := hq.1
    by_cases hm : q.1 ∈ Ioo a b
    · exact ⟨Or.inl hm,
        (hJ' q x.1 y.1 z.1 v.1 hm (isSmoothRectangle_of_mem hq)).regular_or_turned hq0⟩
    have hq₀ := (mem_rectangleModuli_extendFamily_iff J' hm).1 hq
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hm
    rcases hm with hle | hge
    · obtain ⟨h0, hr⟩ := hL x y z v R hR μ hμ hi' q hq₀ (hle.trans (min_le_right _ _))
      exact ⟨Or.inr h0, Or.inr (hr.extendFamily_turned_of_le hp hp' hJ₀ ha hcoef' J' hq0 hle)⟩
    · obtain ⟨h0, hr⟩ := hH x y z v R hR μ hμ hi' q hq₀ (hbH.trans hge)
      exact ⟨Or.inr h0, Or.inl ⟨by linarith, hr.extendFamily_of_le hp hp' hJ₀ ha hcoef J' hge⟩⟩
  have hreg : HasRegularRectanglesWithin Δ p i j l o Jr β := fun x y z v R hR μ hμ hi' q hq =>
    (hall x y z v R hR μ hμ hi' q hq).2
  have hband : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) (R : D.RectClass x y z v), WindsUpTo Δ β R → ∀ μ, μ ≤ -1 →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      ∀ q ∈ rectangleModuli Jr R, q.1 ∈ Ioo a b := fun x y z v R hR μ hμ hi' q hq =>
    (hall x y z v R hR μ (by omega) hi' q hq).1.resolve_right (by omega)
  have hlargeR : ∀ S > b / 2, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S K₁ K₂ z := fun S hS z hz => by
    rw [show Jr (2 * S, z) = J₀ (2 * S, z) from
      extendFamily_eq_of_height J' (fun hm => by linarith [hm.2]) z]
    exact hlarge₀ S (by linarith) z hz
  have hsmallR : ∀ h, 0 < h → h ≤ a → ∀ z, (h, z) ∈ rectangleDomain →
      Jr (h, z) = flippedFamily h K₃ K₄ z := fun h h0 hh z hz => by
    rw [show Jr (h, z) = J₀ (h, z) from
      extendFamily_eq_of_height J' (fun hm => by linarith [hm.1]) z]
    exact hsmall₀ h h0 (hh.trans (min_le_left _ _)) z hz
  exact ⟨Jr,
    { nonneg := fun x y z v t q hq k hk =>
        Δ.winding_nonneg_of_rectangle_member' hJr hij.ne hjl.ne hlo.ne hio.ne t.2.2 hq hk
      finite := finite_rectangles_of_windsUpTo Δ hij hjl hlo hJr hJ G he hE hpos ha
        (fun x y z v R hR μ hμ hi' q hq => Ioo_subset_Icc_self (hband x y z v R hR μ hμ hi' q hq))
        hp hp' hreg m
      even := fun x y z v k hk hβ _ => natCast_card_rectangleGlue hij hjl hlo
        (hasEndsOver_of_windsUpTo Δ hij hjl hlo hp hp' m hJ hpath hJr G g₁ g₂ g₃ g₄ ha hlargeR
          hsmallR hK₁.1 hK₂.1 hK₃.1 hK₄.1 hreg (fun x y z v R hR hRi q hq =>
            hJ' q _ _ _ _ (hband x y z v R hR _ le_rfl hRi q hq) (isSmoothRectangle_of_mem hq))
          he hE hk hβ) }⟩

end FurtherTheory.FloerNaturality.Associativity
