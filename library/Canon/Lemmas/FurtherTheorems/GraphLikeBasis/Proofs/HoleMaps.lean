/-
The linear maps of lollipops with rings round the hole of a cut cylinder.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorMaps
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorSides
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorSpan
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.HoleLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripFunctor

/-!
# Lollipops with rings round a hole

The cylinder over a surface with one banded point is cut along a hole.  In the incoming part a
lollipop runs from the strands at the point round the hole; in the outgoing part another one does,
with rings round the strands of both.  With a polynomial in the rings that joins the two rows of
strands, their linear maps compose to a multiple of the map of a morphism of the Temperley-Lieb
category, drawn in the strip over the point.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_lollipopLinks`: the links of lollipops with rings.
* `FurtherTheorems.GraphLikeBasis.exists_upperLollipops`: their linear maps.
-/

noncomputable section

open BordismB hiding cylinder
open CategoryTheory Function GilmerMasbaum FurtherTheorems.IntegralForm FurtherNotions.PointAction
  Polynomial Set
open Canon (PlanarMatching)
open Canon.BHMVPlanar (PetalBox continuous_sectorInv flatLinkSet injective_sectorInv mirror
  netHeight petalCentre petalRow sectorInv sectorLinkSet sectorSet slabMap stripRow vColour)
open Canon.PlanarMatching (petalSize)
open Canon.Skein (IsPlanarTangle IsPositiveEmbedding)
open Canon.Skein.Encircling (planarLift)
open Canon.Skein.LineKink (Space)
open Canon.TL (basis diagram petalBand)
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints PointFilling cableRow integralRing)
open WRT.PointStateSpace (connectedLattice)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {S T : ExtendedSurface} {P : BandedPoints S} (hP : P.count = 1) {i : Fin P.count}
  {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  (hDC : D.IsGluing C (cylinder S) l₁ l₂)
  {Φ : Space → (cylinder S).toBordismB.carrier} {τ : ℝ → ℝ} {d : ℝ}
  (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d) (hd : d ≤ 1 / 20)
  (hτ : ∀ v ∈ Icc (-22 : ℝ) 22, τ (v - 7) = stripLevel v)

/-- The tangle of a lower lollipop lies over the interval. -/
theorem IsLowerLollipop.over_interval (hP : P.count = 1) {a m : ℕ} {T₁ : Set (ℝ × ℝ)}
    {W : Set D.toBordismB.carrier} (hW : IsLowerLollipop P i P.colour l₁ l₂ a m T₁ W) :
    ∀ w ∈ T₁, |w.1 - 3| < 2 := by
  obtain ⟨N, M, b, a, hp, -⟩ := hW.isDrawnTangle.exists_picture (i := i) hP
  exact fun w hw => (hp.over_interval _ (hp.core_subset (.inl (.inl ⟨w, .inl hw, rfl⟩)))).trans
    (by norm_num)

/-- A drawing, turned upside down, is a tangle of the strip round the hole. -/
theorem IsDrawing.isPlanarTangle_sectorInv {m n k : ℕ} {v : PlanarMatching m n} {T : Set (ℝ × ℝ)}
    (h : IsDrawing v.reflect k T) :
    IsPlanarTangle (stripRow (cableRow (3 / 2) m)) (stripRow (cableRow (3 / 2) n)) (-1) 1
      (sectorInv '' (mirror (netHeight 1) '' T)) v k := by
  have hY : (netHeight 1 : ℝ) = 7 := by norm_num [netHeight]
  have h1 := Canon.BHMVPlanar.IsPlanarTangle.mirror h.isPlanarTangle (netHeight 1)
  rw [v.reflect_reflect] at h1
  refine tangle_image h1 continuous_sectorInv injective_sectorInv ?_ fun p hp => ?_
  · rintro (r | r) <;> ext <;>
      simp [Canon.Skein.stripEnd, sectorInv, stripRow, cableRow, strandPlace_zero, hY] <;> norm_num
  · rw [hY] at hp ⊢
    simp only [sectorInv]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ (by norm_num)]; linarith [hp.1]
    · rw [div_le_iff₀ (by norm_num)]; linarith [hp.2]
    · rintro (e | e) <;> rw [div_eq_iff (by norm_num)] at e
      exacts [.inl (by linarith), .inr (by linarith)]

/-- A drawing, turned upside down, lies in the strip round the hole. -/
theorem IsDrawing.abs_sectorInv_lt {m n k : ℕ} {v : PlanarMatching m n} {T : Set (ℝ × ℝ)}
    (h : IsDrawing v k T) : ∀ w ∈ sectorInv '' (mirror (netHeight 1) '' T), |w.1| < 1 := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have h1 : |(mirror (netHeight 1) z).1 - 3| < 3 / 2 := h.over_interval z hz
  rw [sectorInv, abs_div, div_lt_iff₀ (by norm_num)]
  norm_num
  linarith

/-- A drawing, turned upside down, lies between the levels of the strip round the hole. -/
theorem IsDrawing.abs_le_of_mem_neg {m n k : ℕ} {v : PlanarMatching m n} {T : Set (ℝ × ℝ)}
    (h : IsDrawing v.reflect k T) :
    ∀ w ∈ Neg.neg '' (sectorInv '' (mirror (netHeight 1) '' T)), |w.1| ≤ 1 ∧ |w.2| ≤ 1 := by
  rintro _ ⟨w, hw, rfl⟩
  have h1 := tangle_level_mem h.isPlanarTangle_sectorInv hw
  exact ⟨(abs_neg _).trans_le (h.abs_sectorInv_lt w hw).le,
    (abs_neg _).trans_le (abs_le.2 ⟨h1.1, h1.2⟩)⟩

include hP hDC hΦ hτ in
/-- **The links of lollipops with rings**, and of drawings of the strip, through the gluings of a
filling, the cylinder and a test. -/
theorem exists_lollipopLinks {a b m n : ℕ}
    (B : ∀ j, PetalBox (netHeight 1) (petalCentre j) (![a] j) (![b] j)) {ι κ₁ κ₂ : Type}
    {T₁ : ι → Set (ℝ × ℝ)} {M : ι → PlanarMatching m (petalSize ![a])} {k₁ : ι → ℕ}
    (hT₁ : ∀ j, IsPlanarTangle (cableRow (3 / 2) m) (petalRow ![a]) (-2) (-(4 / 5)) (T₁ j) (M j)
      (k₁ j))
    {W : ι → Set D.toBordismB.carrier}
    (hW : ∀ j, IsLowerLollipop P i P.colour l₁ l₂ a m (T₁ j) (W j))
    {T₂ : κ₁ → Set (ℝ × ℝ)} {R : κ₁ → PlanarMatching (petalSize ![b]) n} {k₂ : κ₁ → ℕ}
    (hT₂ : ∀ r, IsPlanarTangle (petalRow ![b]) (cableRow (3 / 2) n) (netHeight 1 + 4 / 5) 9 (T₂ r)
      (R r) (k₂ r)) (hT₂' : ∀ r, ∀ w ∈ T₂ r, |w.1 - 3| < 2)
    {V : κ₁ → Set (cylinder S).toBordismB.carrier}
    (hV : ∀ r, IsDrawnTangle P (update P.colour i n) (fun _ => 0)
      (fun _ => upperDrawing b (T₂ r)) (V r))
    (hVl : ∀ r, Disjoint (V r) (range l₁))
    {σ : ℕ → Finset ℝ} {η : ℕ → ℝ} (hσ : ∀ k, 0 < η k ∧ ∀ t ∈ σ k, |t| + η k < 3 / 4 ∧
      ∀ t' ∈ σ k, t ≠ t' → 2 * η k < |t - t'|)
    (hVr : ∀ r k, Disjoint (V r) ((Φ ∘ turnOver ∘ slabMap (B 0).chart) '' ringSet (σ k) (η k)))
    (hl : ∀ k, Disjoint (range l₁) ((Φ ∘ turnOver ∘ slabMap (B 0).chart) '' ringSet (σ k) (η k)))
    {T₃ : κ₂ → Set (ℝ × ℝ)} {v : κ₂ → PlanarMatching m n} {k₃ : κ₂ → ℕ}
    (hT₃ : ∀ r, IsDrawing (v r).reflect (k₃ r) (T₃ r))
    {V' : κ₂ → Set (cylinder S).toBordismB.carrier}
    (hV' : ∀ r, IsDrawnTangle P (update P.colour i n) (update P.colour i m)
      (stripDrawings i P.colour (T₃ r)) (V' r))
    (F : PointFilling (P.recolour (update P.colour i m)))
    (t : PointFilling.Test (P.recolour (update P.colour i n))) (WZ : ExtendedBordismB F.1.1 S)
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (cylinder S).toBordismB.carrier → WZ.toBordismB.carrier}
    {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
    {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (cylinder S) WZ j₁ j₂) (hg : WZ.IsGluing t.2.1 X g₁ g₂) :
    ∃ (Φ' : Space → X.toBordismB.toOther.carrier)
      (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
      (L : ι → κ₁ → ℕ → Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier)
      (L' : κ₂ → Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
      IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation Φ' ∧
      Disjoint (Bundle.TotalSpace.proj '' O) (range Φ') ∧
      (∀ j r k, (L j r k).support = O ∪ sectorLinkSet (Canon.collarModel 2) Φ' B
        (cableRow (3 / 2) m) (cableRow (3 / 2) n) (T₁ j) (T₂ r) (σ k)) ∧
      (∀ r, (L' r).support = O ∪ flatLinkSet (Canon.collarModel 2) Φ' (cableRow (3 / 2) m)
        (cableRow (3 / 2) n) (sectorInv '' (mirror (netHeight 1) '' T₃ r))) ∧
      (∀ j r k, WRT.IsSwept X (L j r k) (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (l₁ '' W j ∪ l₂ '' (l₂ ⁻¹'
        (V r ∪ (Φ ∘ turnOver ∘ slabMap (B 0).chart) '' ringSet (σ k) (η k))))) ∪ g₂ '' t.2.2.1)) ∧
      ∀ r, WRT.IsSwept X (L' r) (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' V' r) ∪ g₂ '' t.2.2.1) := by
  have hs : ∀ U, stripDrawings i P.colour U = fun _ => U := fun U => funext fun l => by
    have : Subsingleton (Fin P.count) := by rw [hP]; infer_instance
    rw [Subsingleton.elim l i, stripDrawings, update_self]
  have hr : ∀ η, ringSet ∅ η = ∅ := fun η => by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨-, t, ht, -⟩ := hq
    exact absurd ht (Finset.notMem_empty t)
  refine Exists.elim (hΦ.exists_ringLinks hτ hP (B 0) F t WZ hj hg
    (γ := (ι × κ₁ × ℕ) ⊕ κ₂)
    (U := Sum.elim (fun z => upperDrawing b (T₂ z.2.1) ∪ lowerDrawing a (T₁ z.1)) T₃)
    (V := Sum.elim (fun z => V z.2.1 ∪ l₁ '' W z.1) V')
    (Y := Sum.elim (fun z => Neg.neg '' sectorSet B (T₁ z.1) (T₂ z.2.1))
      fun r => Neg.neg '' (sectorInv '' (mirror (netHeight 1) '' T₃ r)))
    (R := Sum.elim (fun _ => {p | (∃ r, p.1 = (B 0).row r) ∧ |p.2| < 1}) fun _ => ∅)
    (σ := Sum.elim (fun z => σ z.2.2) fun _ => ∅) (η := Sum.elim (fun z => η z.2.2) fun _ => 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun Φ' ⟨O, L, h1, h2, h3, h4⟩ => ?_
  · rintro (z | r)
    · exact (hV z.2.1).union hP (hW z.1).isDrawnTangle
        ((hVl z.2.1).mono_right (image_subset_range ..))
    · exact hs (T₃ r) ▸ hV' r
  · rintro (z | r)
    · refine Eq.trans (congrArg _ ?_) (flip_lollipops B (T₁ z.1) (T₂ z.2.1) m n)
      simp only [Sum.elim_inl, stripLines, strandLines_zero, union_empty]
      ac_rfl
    · refine (flip_stripLines (T₃ r) m n).trans ?_
      simp only [Sum.elim_inr, image_empty, union_empty]
  · rintro (z | r)
    · exact abs_le_of_mem_neg_sectorSet B (hT₁ z.1) ((hW z.1).over_interval hP) (hT₂ z.2.1)
        (hT₂' z.2.1)
    · exact (hT₃ r).abs_le_of_mem_neg
  · rintro (z | r) q hq
    · obtain ⟨⟨r, hr⟩, -⟩ := hq
      exact (congrArg abs hr).trans_le (((B 0).abs_pos_lt _).le.trans (by norm_num))
    · exact absurd hq (notMem_empty q)
  · rintro (z | r)
    exacts [(hσ z.2.2).1, one_pos]
  · rintro (z | r) u hu
    · exact ⟨by linarith [((hσ z.2.2).2 u hu).1, (hσ z.2.2).1], ((hσ z.2.2).2 u hu).2⟩
    · exact absurd hu (Finset.notMem_empty u)
  · rintro (z | r)
    · exact disjoint_union_left.2 ⟨hVr z.2.1 z.2.2,
        (hl z.2.2).mono_left (image_subset_range ..)⟩
    · simp [hr]
  have h5 := (isPositiveEmbedding_iff.1 h1).1
  refine ⟨Φ' ∘ spaceHalfTurn, O, fun j r k => L (.inl (j, r, k)), fun r => L (.inr r),
    isPositiveEmbedding_change h1 (isPositiveEmbedding_scale (s := ![-1, -1, 1]) (c := ![6, 7, 0])
      (by simp) fun p k => by fin_cases k <;> simp [spaceHalfTurn] <;> ring),
    h2.mono_right (range_comp_subset_range _ _), fun j r k => ?_, fun r => ?_, fun j r k => ?_,
    fun r => ?_⟩
  · exact (h3 (.inl (j, r, k))).trans (congrArg (O ∪ ·) (sectorLinkSet_comp B h5 (T₁ j) (T₂ r)
      (fun t ht => by linarith [((hσ k).2 t ht).1, (hσ k).1]) m n).symm)
  · refine (h3 (.inr r)).trans (congrArg (O ∪ ·) ?_)
    rw [flatLinkSet_comp h5]
    simp [planarLift]
  · refine cast (congrArg (fun K => WRT.IsSwept X (L (.inl (j, r, k)))
      (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' K) ∪ g₂ '' t.2.2.1)) ?_) (h4 (.inl (j, r, k)))
    rw [image_preimage_eq_of_subset]
    · exact (union_right_comm _ _ _).trans (union_comm _ _)
    · intro z hz
      have h6 : z ∈ range l₁ ∪ range l₂ := hDC.1.range_union.symm.subset (mem_univ z)
      exact h6.resolve_left fun h7 => hz.elim (fun h8 => (hVl r).notMem_of_mem_left h8 h7)
        fun h8 => (hl k).notMem_of_mem_left h7 h8
  · refine cast (congrArg (fun K => WRT.IsSwept X (L (.inr r))
      (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' K) ∪ g₂ '' t.2.2.1)) ?_) (h4 (.inr r))
    simp [hr]

include hP hΦ hd hτ in
/-- **Upper lollipops with rings.**  The outgoing part has tangles from no points to the `n` strands
at the banded point: a lollipop of colour `b` with the matching `R` and `k` rings round its strands
and those of a lollipop of the incoming part. -/
theorem exists_upperLollipops {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ}
    (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0) [Nonempty T.surface.carrier]
    [ConnectedSpace C.toBordismB.carrier] (n : ℕ) :
    ∃ (U : ∀ b, PlanarMatching (petalSize ![b]) n → ℕ → Set C.toBordismB.carrier)
      (hU : ∀ b R k, IsThrough (BandedPoints.empty T) (P.recolour (update P.colour i n))
        C.toBordismB (U b R k)),
      (∀ b R k, ∀ u ∈ U b R k, ∃ q : Space, (cylinderDiffeomorph S.surface (l₂ u)).2 =
        (cylinderDiffeomorph S.surface (Φ q)).2) ∧
      (∀ b R {q : ℂ[X]},
        q ∈ Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j) →
        ∀ x : RawSpace p A (BandedPoints.empty T),
          toState p A _ x ∈ connectedLattice p A (BandedPoints.empty T) →
          toState p A _ (∑ k ∈ Finset.range (q.natDegree + 1),
            q.coeff k • throughMap hp hA (hU b R k) x) ∈ connectedLattice p A _) ∧
      ∀ {a m k : ℕ} {T₁ : Set (ℝ × ℝ)} {W : Set D.toBordismB.carrier}
        {M : PlanarMatching m (petalSize ![a])}
        (hW : IsLowerLollipop P i P.colour l₁ l₂ a m T₁ W),
        IsPlanarTangle (cableRow (3 / 2) m) (petalRow ![a]) (-2) (-(4 / 5)) T₁ M k →
        ∀ {b : ℕ} {q : ℂ[X]}, IsRowPolynomial A δ (a + b) q →
        ∀ c : PlanarMatching (petalSize ![b]) n → ℂ,
          (∑ R, ∑ k ∈ Finset.range (q.natDegree + 1), (c R * q.coeff k) •
              throughMap hp hA (hU b R k)) ∘ₗ throughMap hp hA (hW.isThrough hDC) =
            q.eval δ • stripMap i P.colour hp hA m n (δ ^ k • diagram δ M ≫
              petalBand δ ![a] ![b] ≫ ∑ R, c R • diagram δ R) := by
  classical
  obtain ⟨G, ε, B, hB⟩ := Canon.BHMVPlanar.exists_sectorBoxes
  obtain ⟨σ, η, hσ⟩ := exists_ringLevels
  obtain ⟨T₁', hT₁'⟩ := exists_lowerTangles
  obtain ⟨T₂, hT₂⟩ := exists_upperTangles
  -- the lollipops
  have hup : ∀ b (R : PlanarMatching (petalSize ![b]) n), ∃ V,
      IsDrawnTangle P (update P.colour i n) (fun _ => 0) (fun _ => upperDrawing b (T₂ b n R)) V ∧
      Disjoint V (range l₁) ∧ Disjoint V ((Φ ∘ turnOver ∘ slabMap (B 0 0 0).chart) ''
        {q : Space | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}) := fun b R => by
    obtain ⟨h1, h2, h3, h4⟩ := hT₂ b n R
    refine exists_upperTangle hP hΦ hτ (B 0 0 0) (fun z hz => (tangle_level_mem h1 hz).2) h4 h3 ?_
    have := (disjoint_lowerSet_upperSet_cylinder (B ![b] ![b]) (hT₁' b n R.reflect).1 h1).mono_left
      subset_union_right
    rwa [(hB _ _ _).1] at this ⊢
  choose V hV hVl hVr using hup
  -- the rings
  choose N b₀ W₀ hb₀ hb₀' hW₀ hcore using fun k => hΦ.exists_holeBands (B 0 0 0) (hσ k).2.1
    fun t ht => ((hσ k).2.2 t ht).2
  have hring : ∀ k, ringSet (σ k) (η k) ⊆
      {q : Space | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5} := fun k q ⟨h1, t, ht, h2⟩ =>
    ⟨h1, by
      have := ((hσ k).2.2 t ht).1
      have := abs_add_le (q 1 - t) t
      rw [sub_add_cancel] at this
      linarith⟩
  have hring' : ∀ k, Disjoint (range l₁)
      ((Φ ∘ turnOver ∘ slabMap (B 0 0 0).chart) '' ringSet (σ k) (η k)) := fun k => by
    rw [disjoint_right]
    rintro _ ⟨q, hq, rfl⟩
    have h1 := (hring k hq).1
    have := sq_abs (q 0)
    have := sq_abs (q 2)
    have := abs_nonneg (q 0)
    have := abs_nonneg (q 2)
    refine hΦ.ring_notMem (B 0 0 0) (by nlinarith) ?_
    by_contra! h
    nlinarith
  have hVσ := fun b R k => (hVr b R).mono_right (image_mono (hring k))
  have hUl : ∀ b R k, Disjoint (range l₁) (V b R ∪
      (Φ ∘ turnOver ∘ slabMap (B 0 0 0).chart) '' ringSet (σ k) (η k)) := fun b R k =>
    disjoint_union_right.2 ⟨(hVl b R).symm, hring' k⟩
  have hU : ∀ b R k, IsThrough (BandedPoints.empty T) (P.recolour (update P.colour i n))
      C.toBordismB (l₂ ⁻¹' (V b R ∪
        (Φ ∘ turnOver ∘ slabMap (B 0 0 0).chart) '' ringSet (σ k) (η k))) := fun b R k => by
    rw [← hb₀' k]
    refine isThrough_preimage_union hDC (hV b R) (hb₀ k) ?_ fun z hz => ?_
    · rw [hb₀']
      exact (hVσ b R k).symm
    · rw [hb₀'] at hz
      exact (hUl b R k).notMem_of_mem_right hz
  refine ⟨_, hU, fun b R k u hu => ?_, fun b R q hq x hx => ?_,
    fun {a m k T₁ W M} hW hT₁ {b q} hq c => ?_⟩
  · rcases hu with hu | ⟨q, -, hq⟩
    · obtain ⟨N, M, b, a, hp, hVe⟩ := (hV b R).exists_picture (i := i) hP
      rw [hVe] at hu
      obtain ⟨z, hz, hz'⟩ := hu
      have hz1 := hp.subset_window hz
      refine ⟨!₂[3 + 3 / 2 * ((z.1 - 3) / (3 / 2)), 0, 1 / 2], ?_⟩
      rw [(hΦ.line _ (window_arg_mem hz1.1) 0).2, ← hz']
      exact (pictureChart_coords stripLevel_spec.1 i hz1.2).2
    · exact ⟨_, congrArg (fun z => (cylinderDiffeomorph S.surface z).2) hq.symm⟩
  · exact hΦ.sum_throughMap_mem_connectedLattice (B 0 0 0) hDC (by omega) hp hA hq hσ (hVr b R)
      (hU b R) (fun k => rfl) hx
  · -- the lower lollipops: the given one and one for each matching
    choose W' hW' using fun Q : PlanarMatching m (petalSize ![a]) => exists_isLowerLollipop
      (c := P.colour) hP hDC hΦ hd hτ (fun z hz => (tangle_level_mem (hT₁' a m Q).1 hz).1)
      (hT₁' a m Q).2.2.2 (hT₁' a m Q).2.2.1
    let Mf : Option (PlanarMatching m (petalSize ![a])) → PlanarMatching m (petalSize ![a]) :=
      fun j => j.elim M id
    let Tf : Option (PlanarMatching m (petalSize ![a])) → Set (ℝ × ℝ) :=
      fun j => j.elim T₁ (T₁' a m)
    let Wf : Option (PlanarMatching m (petalSize ![a])) → Set D.toBordismB.carrier :=
      fun j => j.elim W W'
    have hWf : ∀ j, IsLowerLollipop P i P.colour l₁ l₂ a m (Tf j) (Wf j) := fun j => by
      cases j
      exacts [hW, hW' _]
    have hTf : ∀ j, IsPlanarTangle (cableRow (3 / 2) m) (petalRow ![a]) (-2) (-(4 / 5)) (Tf j)
        (Mf j) (j.elim k fun _ => 0) := fun j => by
      cases j
      exacts [hT₁, (hT₁' _ _ _).1]
    have hTf' : ∀ j, ∀ w ∈ Tf j, |w.1 - 3| < 2 := fun j => (hWf j).over_interval hP
    -- the drawings of the matchings
    choose Tv hTv using fun v : PlanarMatching m n => exists_isDrawing v.reflect
    choose Vv hVv using fun v => (hTv v).exists_isDrawnTangle i P.colour
    have hrow := fun c => WRT.cableRow_spec (lam := 3 / 2) (by norm_num) c
    have hG : (B ![a] ![b] 0).chart = (B 0 0 0).chart := (hB _ _ _).1.trans (hB _ _ _).1.symm
    set y := δ ^ k • diagram δ M ≫ petalBand δ ![a] ![b] ≫ ∑ R, c R • diagram δ R with hy
    have key := sum_throughMap_door_eq (P := P.recolour (update P.colour i m))
      (Q := P.recolour (update P.colour i n)) hp hA hδ hδ0 hDC (B ![a] ![b]) (q := q) hq.1 hq.2
      (hrow m).1 (hrow n).1 (hrow m).2 (hrow n).2 c (M := Mf) (r := some) (fun R => rfl) hTf hTf'
      (fun R => (hT₂ b n R).1) (fun R w hw => ((hT₂ b n R).2.1 w hw).trans (by norm_num)) (τ := σ)
      (fun j _ => ⟨(hσ j).1, fun t ht => by linarith [((hσ j).2.2 t ht).1, (hσ j).2.1]⟩)
      (fun v => (hTv v).isPlanarTangle_sectorInv) (fun v => (hTv v).abs_sectorInv_lt)
      (fun j => (hWf j).isThrough hDC) (fun R k => hU b R k) (fun v => (hVv v).isThrough)
      (fun F t WZ j₁ j₂ X g₁ g₂ hj hg => by
        obtain ⟨Φ', O, L, L', h1, h2, h3, h4, h5, h6⟩ := exists_lollipopLinks hP hDC hΦ hτ
          (B ![a] ![b]) hTf hWf (fun R => (hT₂ b n R).1)
          (fun R w hw => ((hT₂ b n R).2.1 w hw).trans (by norm_num)) (hV b) (hVl b)
          (fun k => (hσ k).2) (fun R k => by rw [hG]; exact hVσ b R k)
          (fun k => by rw [hG]; exact hring' k) hTv hVv F t WZ hj hg
        rw [hG] at h5
        exact ⟨Φ', O, L, L', h1, h2, fun j R k _ => h3 j R k, h4, fun j R k _ => h5 j R k, h6⟩)
      none (cV := (basis δ m n).repr y) ((basis δ m n).sum_repr y).symm
    have hv : ∀ v, throughMap hp hA (hVv v).isThrough = stripMap i P.colour hp hA m n
        (diagram δ v) := fun v =>
      (drawnMap_eq i P.colour hp hA hδ hδ0 (hTv v) (hVv v)).trans (by rw [pow_zero, one_smul])
    simp only [pow_zero, inv_one, mul_one, hv] at key
    rw [← (basis δ m n).sum_repr y, map_sum]
    simp only [map_smul, Canon.TL.basis_apply]
    exact key

end FurtherTheorems.GraphLikeBasis

end
