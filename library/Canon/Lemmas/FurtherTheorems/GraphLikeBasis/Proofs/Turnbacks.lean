/-
Turnbacks at banded points and the linear maps of drawn tangles.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripFunctor
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.KilledTurnbacks
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.Reversal

/-!
# Turnbacks and drawn tangles

The tangle of the cylinder with a cap and a cup between two neighbouring strands of a banded point
turns every 3-manifold with a tangle into one which turns back between the strands.  A 3-manifold
which turns back there already is only multiplied by the value of a loop.  So the classes of the
turnbacks are the image of the linear map of this tangle.

The pictures of a cap with its cup and of the straight strands, behind the boundary of others, have
proportional values on the turnbacks.  The pairing of 3-manifolds with the opposite orientation of
others is Hermitian, so the same holds in front of the boundary.

## Main results

* `FurtherTheorems.GraphLikeBasis.stripMap_capCup`
-/

noncomputable section

open BordismB Function Set GilmerMasbaum FurtherNotions.PointAction CategoryTheory
open Canon (PlanarMatching)
open Canon.BHMVPlanar (sectorMap stripRow)
open Canon.PlanarMatching (capCup)
open Canon.Skein (IsPlanarTangle stripEnd)
open Canon.TL (diagram)
open FurtherTheorems.IntegralForm (reversedTest testValue_reversedTest)
open WRT (BandedPoints PointFilling cableRow)
open WRT.PointFilling (Test testValue)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {S : ExtendedSurface}

include hp hA in
/-- The value of a test depends on the class alone. -/
theorem testValue_congr {P : BandedPoints S} {F G : PointFilling P}
    (h : rawMk p A F = rawMk p A G) (t : Test P) : testValue p A t F = testValue p A t G := by
  have h0 := (toRaw_eq_zero_iff hp hA (a := Finsupp.single F 1 - Finsupp.single G 1)).1
    (by rw [map_sub, toRaw_single, toRaw_single, h, sub_self]) t
  rwa [map_sub, PointFilling.testEval_single, PointFilling.testEval_single, one_mul, one_mul,
    sub_eq_zero] at h0

/-- Every test is a 3-manifold with a tangle and with the opposite orientation. -/
theorem exists_reversedTest_eq {P : BandedPoints S} (t : Test P) :
    ∃ R : PointFilling P, reversedTest R = t := by
  obtain ⟨E, N, K, hK⟩ := t
  obtain ⟨N, rfl⟩ : ∃ N', N = ExtendedBordismB.reverse N' := by
    obtain ⟨W, w⟩ := N
    obtain ⟨W, rfl⟩ : ∃ W', W = BordismB.reverse W' := ⟨W.reverse, W.reverse_reverse.symm⟩
    exact ⟨⟨W, -w⟩, congrArg _ (neg_neg w).symm⟩
  exact ⟨⟨E, N, K, hK⟩, rfl⟩

/-- A tangle between the strands of a cable round the hole of a stick is a drawing. -/
theorem isDrawing_sectorMap {n : ℕ} {v : PlanarMatching n n} {W : Set (ℝ × ℝ)}
    (hT : IsPlanarTangle (stripRow (cableRow (3 / 2) n)) (stripRow (cableRow (3 / 2) n)) (-1) 1
      W v 0)
    (hweb : HasWeb (range (stripRow (cableRow (3 / 2) n))) (range (stripRow (cableRow (3 / 2) n)))
      (-1) 1 W)
    (hW : ∀ w ∈ W, |w.1| < 3 / 4) : IsDrawing v 0 (sectorMap '' W) := by
  have hs : ∀ (r : Fin n) (y : ℝ), sectorMap (stripRow (cableRow (3 / 2) n) r, y) =
      (strandPlace n r 0, 7 / 2 + 11 / 2 * y) := fun r y => by
    rw [stripRow_cableRow, sectorMap_strand]
  have hd : ∀ v, HasDerivAt (fun v : ℝ => 7 / 2 + 11 / 2 * v) (11 / 2 * 1) v := fun v =>
    ((hasDerivAt_id v).const_mul _).const_add _
  have h := hweb.image (by norm_num) (α := 2) (β := 3) (ψ := fun v => 7 / 2 + 11 / 2 * v)
    (lo' := -2) (hi' := 9) two_ne_zero (by fun_prop) (fun v => by rw [(hd v).deriv]; norm_num)
    (by norm_num) (by norm_num) fun v => abs_ne_of_mem_levels (by norm_num) (by norm_num)
  have e : (fun u : ℝ => 2 * u + 3) '' range (stripRow (cableRow (3 / 2) n)) =
      range fun r => strandPlace n r 0 := by
    rw [← range_comp]
    exact congrArg range (funext fun r => (add_comm _ _).trans (congrArg Prod.fst (hs r 0)))
  rw [e] at h
  refine ⟨?_, tangle_image hT (f := sectorMap) (by unfold sectorMap; fun_prop) (fun z w e => ?_)
    (by rintro (r | r) <;> exact (hs r _).trans (by norm_num [stripEnd]))
    fun z hz => ⟨⟨?_, ?_⟩, fun h => h.imp (fun h => ?_) fun h => ?_⟩, ?_⟩
  · rwa [show sectorMap = fun z => (2 * z.1 + 3, 7 / 2 + 11 / 2 * z.2) from
      funext fun z => Prod.ext (add_comm _ _) rfl]
  · have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    simp only [sectorMap] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  · show -2 ≤ 7 / 2 + 11 / 2 * z.2
    linarith [hz.1]
  · show 7 / 2 + 11 / 2 * z.2 ≤ 9
    linarith [hz.2]
  · have h : 7 / 2 + 11 / 2 * z.2 = -2 := h
    linarith
  · have h : 7 / 2 + 11 / 2 * z.2 = 9 := h
    linarith
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 (hW z hz)
    exact abs_lt.2 ⟨by simp only [sectorMap]; linarith, by simp only [sectorMap]; linarith⟩

/-- The cap kills the difference of a loop value and the cap with its cup. -/
theorem sum_capCup_comp_capAt {δ : ℂ} {m n l : ℕ} (h : n = m + 2) (hl : l < n - 1)
    (r : Fin (m + 1)) (hr : (r : ℕ) = l) :
    (∑ D, (Pi.single (PlanarMatching.id n) δ - Pi.single (capCup ⟨l, hl⟩) 1 :
        PlanarMatching n n → ℂ) D • diagram δ D) ≫
      eqToHom (congrArg (Canon.TLCat.of δ) h) ≫ diagram δ (PlanarMatching.capAt r) = 0 := by
  subst h hr
  have h1 := capCup_comp (δ := δ) (i := ⟨r, hl⟩) (PlanarMatching.capAt r) fun _ => capAt_partner r
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, one_smul, eqToHom_refl, Category.id_comp, h1,
    Preadditive.sub_comp, Linear.smul_comp, diagram_id, sub_self]

variable {B : BandedPoints S} {c : Fin B.count → ℕ} {i : Fin B.count} {k k' : Fin (c i)}
  (hk : (k : ℕ) + 1 = k')
include hk

/-- Pictures of all matchings of the strands at all points, straight for the straight ones.  The
picture of a cap between the strands `k` and `k'` of the point `i` turns back there. -/
theorem exists_turnbackPictures (l : Fin B.count) (v : PlanarMatching (c l) (c l)) :
    ∃ (W : Set (ℝ × ℝ)) (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsPlanarTangle (stripRow (cableRow (3 / 2) (c l))) (stripRow (cableRow (3 / 2) (c l))) (-1) 1
          W v 0 ∧
        (∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) ∧
        IsFlatPicture (c l) (c l) (stickSet (c l) W) b a ∧
        (v = PlanarMatching.id (c l) → stickSet (c l) W = strandLines (c l) (Icc (-24) 24) ∧
          Skein.bandSet b ∪ Skein.arcSet a = strandBands (c l) (Icc (-24) 24)) ∧
        ∀ h : i = l, v.partner (.inl (h ▸ k)) = .inl (h ▸ k') → IsDrawing v 0 (sectorMap '' W) ∧
          IsConnected (stickSet (c l) W ∩ columnShare (c l) (h ▸ k) (h ▸ k') (17 / 8)) ∧
          Skein.bandSet b ∪ Skein.arcSet a ⊆ columnGuard (c l) (h ▸ k) (h ▸ k') (17 / 8) ∪
            strandBands (c l) (Icc (-24) (-22)) ∪ strandBands (c l) (Icc 22 24) := by
  by_cases h : ∃ h : i = l, v.partner (.inl (h ▸ k)) = .inl (h ▸ k')
  · obtain ⟨rfl, h⟩ := h
    obtain ⟨W, N, M, b, a, hT, hweb, hW, hp, hS, hU⟩ := exists_turnbackPicture v hk.symm h
    refine ⟨W, N, M, b, a, hT, fun w hw => ⟨(hW w hw).trans (by norm_num), tangle_level_mem hT hw⟩,
      hp, fun e => ?_, fun _ _ => ⟨isDrawing_sectorMap hT hweb hW, hS, hU⟩⟩
    subst e
    exact absurd h (by simp [PlanarMatching.id])
  · obtain ⟨W, N, M, b, a, hT, hW, hp, hid⟩ := exists_stick (c l) v
    exact ⟨W, N, M, b, a, hT, hW, hp.1, fun e => ⟨hid e, hp.2.1 e⟩, fun e h' => absurd ⟨e, h'⟩ h⟩

variable {δ : ℂ} (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0)
include hδ hδ0

/-- The tangle with a cap and a cup between two neighbouring strands makes turnbacks, and behind the
boundary it multiplies them by the value of a loop. -/
theorem exists_turnbackMap (hodd : Odd p) :
    ∃ (T : Fin B.count → Set (ℝ × ℝ)) (V : Set (cylinder S.surface).carrier)
      (h : IsDrawnTangle B c c T V),
      IsDrawing (capCup ⟨k, by omega⟩ : PlanarMatching (c i) (c i)) 0 (T i) ∧
      (∀ l ≠ i, T l = strandLines (c l) (Icc (-2) 9)) ∧
      (∀ F : PointFilling (B.recolour c), ∃ G : PointFilling (B.recolour c),
        G.TurnsBackAt i k k' ∧ drawnMap hp hA h (rawMk p A F) = rawMk p A G) ∧
      ∀ F : PointFilling (B.recolour c), F.TurnsBackAt i k k' →
        ∀ G G' : PointFilling (B.recolour c), drawnMap hp hA h (rawMk p A G) = rawMk p A G' →
          δ * testValue p A (reversedTest G) F = testValue p A (reversedTest G') F := by
  classical
  choose W N M b a hT hW hpic hid hturn using exists_turnbackPictures (B := B) (c := c) hk
  obtain ⟨hθ, hθτ⟩ := stripLevel_spec
  set U : PlanarMatching (c i) (c i) := capCup ⟨k, by omega⟩ with hU
  have hUk : U.partner (.inl k) = .inl k' := (isCupCapAt_capCup ⟨k, by omega⟩).2.1.trans
    (congrArg _ (Fin.ext hk))
  let v₀ : ∀ l, PlanarMatching (c l) (c l) := update (fun l => PlanarMatching.id (c l)) i U
  have hv₀ : v₀ i = U := update_self ..
  let pic : (∀ l, PlanarMatching (c l) (c l)) → Set (cylinder S.surface).carrier := fun v =>
    ⋃ l, pictureChart B stripLevel l '' (Skein.bandSet (b l (v l)) ∪ Skein.arcSet (a l (v l)))
  have hpics : ∀ v, IsDrawnTangle B c c (fun l => sectorMap '' W l (v l)) (pic v) := fun v =>
    ⟨_, _, _, _, fun l => hpic l (v l), rfl⟩
  have h : IsDrawnTangle B c c
      (update (fun l => strandLines (c l) (Icc (-2) 9)) i (sectorMap '' W i U)) (pic v₀) := by
    refine ⟨_, _, _, _, fun l => ?_, rfl⟩
    rcases eq_or_ne l i with rfl | hl
    · have := hpic l (v₀ l)
      rw [update_self]
      rwa [hv₀] at this ⊢
    · have e : v₀ l = PlanarMatching.id (c l) := update_of_ne hl ..
      rw [update_of_ne hl, stripLines_strandLines, ← (hid l _ e).1]
      exact hpic l (v₀ l)
  refine ⟨_, _, h, ?_, fun l hl => update_of_ne hl .., fun F => ?_, fun F hF G G' hG => ?_⟩
  · rw [update_self]
    exact (hturn i U rfl hUk).1
  · obtain ⟨X, j₁, j₂, hj⟩ := ExtendedBordismB.exists_extendedGluing F.2.1
      (FurtherNotions.QuantumAction.cylinder S)
    obtain ⟨-, hS, hb⟩ := hturn i (v₀ i) rfl (hv₀.symm ▸ hUk)
    obtain ⟨ha, hc, O, hO, hWO⟩ := isConnected_pictures (P := B.recolour c)
      (θ := fun _ => stripLevel) (fun _ => hθ) (fun l => hpic l (v₀ l)) hk
      (by constructor <;> norm_num) hb hS
    obtain ⟨i₁, i₂, hT', hg, hG⟩ := WRT.PointStateSpace.exists_turnsBackAt ha hc hO hWO hj
      (h.isThrough.isTangle hj) rfl
    exact ⟨⟨F.1, F.2.1, _, hT'⟩, hG, throughMap_rawMk hp hA _ hT' hg rfl⟩
  · obtain ⟨ρ, hρ, hconn, hO⟩ := hF
    obtain ⟨j₁, j₂, hj, hset⟩ := G.exists_isGluing_cylinder_self
    let X : (∀ l, PlanarMatching (c l) (c l)) → PointFilling (B.recolour c) := fun v =>
      ⟨G.1, G.2.1, j₁ '' G.2.2.1 ∪ j₂ '' pic v,
        (hpics v).isThrough.isTangle (M := FurtherNotions.QuantumAction.cylinder S) hj⟩
    let f : PlanarMatching (c i) (c i) → ℂ :=
      Pi.single (PlanarMatching.id (c i)) δ - Pi.single U 1
    have hf : ∀ (m : ℕ) (e : c i = m + 2) (r : Fin (m + 1)), (r : ℕ) = k →
        (∑ D, f D • diagram δ D) ≫ eqToHom (congrArg (Canon.TLCat.of δ) e) ≫
          diagram δ (PlanarMatching.capAt r) = 0 := fun m e r hr =>
      sum_capCup_comp_capAt (δ := δ) e (by omega) r hr
    have key : ∑ D, f D * testValue p A (reversedTest
        (X (update (fun l => PlanarMatching.id (c l)) i D.reflect))) F = 0 :=
      FurtherTheorems.IntegralForm.sum_testValue_pictures_eq_zero (P := B.recolour c) hp hA
        hδ hδ0 hθ hθτ hpic hW hT G hj (L := fun v => (X v).2.2.1) (fun _ => rfl)
        (fun v => (X v).2.2.2) (fun l => PlanarMatching.id (c l)) hk (f := f) hf F hρ hconn hO
    have hsum : ∀ g : PlanarMatching (c i) (c i) → ℂ,
        ∑ D, f D * g D = δ * g (PlanarMatching.id (c i)) - g U := fun g => by
      simp [f, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
    rw [hsum, sub_eq_zero, reflect_id, update_eq_self, hU, reflect_capCup] at key
    have hX : X (fun l => PlanarMatching.id (c l)) = G := by
      have e : j₁ '' G.2.2.1 ∪ j₂ '' pic (fun l => PlanarMatching.id (c l)) = G.2.2.1 := by
        refine Eq.trans ?_ hset.symm
        rw [← iUnion_straightPictures (B.recolour c) (θ := fun _ => stripLevel) (fun _ => hθ)]
        exact congrArg (fun V => j₁ '' G.2.2.1 ∪ j₂ '' V) (iUnion_congr fun l =>
          congrArg _ (hid l _ rfl).2)
      exact congrArg (fun L => (⟨G.1, G.2.1, L⟩ : PointFilling (B.recolour c))) (Subtype.ext e)
    rw [hX] at key
    refine key.trans ?_
    rw [testValue_reversedTest hodd hp hA, testValue_reversedTest hodd hp hA F G']
    exact congrArg _ (testValue_congr hp hA
      ((throughMap_rawMk hp hA h.isThrough (F := G) (X v₀).2.2.2 hj rfl).symm.trans hG) _)

/-- In the strip over one point a cap and its cup take every 3-manifold to one which turns back
between two neighbouring strands there, and they multiply such 3-manifolds by the value of a
loop. -/
theorem exists_capCupMap (hodd : Odd p) :
    ∃ (T : Fin B.count → Set (ℝ × ℝ)) (V : Set (cylinder S.surface).carrier)
      (h : IsDrawnTangle B c c T V),
      IsDrawing (capCup ⟨k, by omega⟩ : PlanarMatching (c i) (c i)) 0 (T i) ∧
      (∀ l ≠ i, T l = strandLines (c l) (Icc (-2) 9)) ∧
      (∀ F : PointFilling (B.recolour c), ∃ G : PointFilling (B.recolour c),
        G.TurnsBackAt i k k' ∧ drawnMap hp hA h (rawMk p A F) = rawMk p A G) ∧
      ∀ F : PointFilling (B.recolour c), F.TurnsBackAt i k k' →
        drawnMap hp hA h (rawMk p A F) = δ • rawMk p A F := by
  obtain ⟨T, V, h, hT, hoff, h₁, h₂⟩ := exists_turnbackMap hp hA hk hδ hδ0 hodd
  refine ⟨T, V, h, hT, hoff, h₁, fun F hF => ?_⟩
  have hc : starRingEnd ℂ δ = δ := by
    have hc := FurtherTheorems.IntegralForm.conj_coe_eq_inv (by omega) hA
    have hc' : starRingEnd ℂ ((A⁻¹ : ℂˣ) : ℂ) = A := by rw [← hc, Complex.conj_conj]
    rw [hδ, map_sub, map_neg, map_pow, map_pow, hc, hc']
    ring
  obtain ⟨G, hG, hFG⟩ := h₁ F
  rw [hFG]
  have := sum_smul_rawMk_eq hp hA (s := {()}) (s' := {()}) (a := fun _ => 1) (b := fun _ => δ)
    (F := fun _ => G) (G := fun _ => F) fun t => ?_
  · simpa using this
  obtain ⟨R, rfl⟩ := exists_reversedTest_eq t
  obtain ⟨R₁, hR₁, hRR⟩ := h₁ R
  simp only [Finset.sum_singleton, one_mul]
  refine mul_left_cancel₀ hδ0 ?_
  rw [h₂ G hG R R₁ hRR, testValue_reversedTest hodd hp hA, ← h₂ R₁ hR₁ F G hFG, map_mul, hc,
    testValue_reversedTest hodd hp hA, Complex.conj_conj, ← h₂ F hF R R₁ hRR]

omit hk in
/-- **Turnbacks are made by a cap with its cup.**  In the strip over one point a cap and its cup
take every 3-manifold to one which turns back between the strands `k` and `k'` there, and they
multiply such 3-manifolds by the value of a loop. -/
theorem stripMap_capCup (hodd : Odd p) {c : Fin B.count → ℕ} {n : ℕ} {k k' : Fin (update c i n i)}
    (r : Fin (n - 1)) (hk : (k : ℕ) = r) (hk' : (k' : ℕ) = r + 1) :
    (∀ F : PointFilling (B.recolour (update c i n)), ∃ G : PointFilling (B.recolour (update c i n)),
      G.TurnsBackAt i k k' ∧
        stripMap i c hp hA n n (diagram δ (capCup r)) (rawMk p A F) = rawMk p A G) ∧
    ∀ F : PointFilling (B.recolour (update c i n)), F.TurnsBackAt i k k' →
      stripMap i c hp hA n n (diagram δ (capCup r)) (rawMk p A F) = δ • rawMk p A F := by
  obtain ⟨T, V, h, hT, hoff, h₁, h₂⟩ := exists_capCupMap (B := B) hp hA
    (show (k : ℕ) + 1 = k' by omega) hδ hδ0 hodd
  have hcast : ∀ {m : ℕ} (e : m = n) (r' : Fin (m - 1)), (r' : ℕ) = r → ∀ {U : Set (ℝ × ℝ)},
      IsDrawing (capCup r') 0 U → IsDrawing (capCup r) 0 U := by
    rintro _ rfl r' hr U hU
    rwa [← Fin.ext hr]
  have hst : stripDrawings i c (T i) = T := funext fun l => by
    unfold stripDrawings
    rcases eq_or_ne l i with rfl | hl
    · rw [update_self]
    · rw [update_of_ne hl, hoff l hl, update_of_ne hl]
  have hmap : stripMap i c hp hA n n (diagram δ (capCup r)) = drawnMap hp hA h := by
    have := drawnMap_eq i c hp hA hδ hδ0 (D := capCup r)
      ((reflect_capCup r).symm ▸ hcast (update_self ..) _ hk hT) (hst.symm ▸ h)
    rw [pow_zero, one_smul] at this
    exact this.symm
  exact hmap ▸ ⟨h₁, h₂⟩

end FurtherTheorems.GraphLikeBasis

end
