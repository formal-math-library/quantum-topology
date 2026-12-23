/-
The moves of an annulus of the slid component between its two ends.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.DetourTransport
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidEntry

/-!
# The two phases together

An annulus of the slid component passes the pieces of that component, one turn of the band and
the pieces of the parallel of `i`.  Between the end of its first chain and the last turn its moves
are a scalar times the slides with the cup at the mark, one map across the cut and the slides
beside the waiting cup.  Births use this forwards and deaths backwards.

## Main results

* `FoamCat.BandFrame.exists_eq_smul_slidPhases`: **the phases together**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.BandFrame

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T T' : FramedTangle r u v}
  {i c : Fin r} {side : Bool} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)}
  {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}
  (F : BandFrame T T' i (some c) side false j₀ d path z w posZ posW placeZ placeY)
  (M : TangleMarking T) (hi : M.point i = (j₀, posW)) (hc : M.point c = (j₀, posZ))
  {m m' : Fin r → ℕ}
  (hcol : ∀ y : TangleStrand r,
    cableBase m y.1 = cabledWidth (cableBase m') (pushOffStrands i (some c) side false y))
  {a a' : ℕ} (ha : a ≤ m' c) (ha' : a' = (bif side then 0 else m' i) + a) {qf : ℕ → ℤ}
  (hB : qf (blockBottom (pushOffStrands i (some c) side false) T.layers j₀ + 1) = 0)
  (hinside : ∀ l L, T.layers[l]? = some L → ∀ k, 0 < k → k < (laneBlock (pushOffStrands i
      (some c) side false) L).length →
    qf (pushedBottom (pushOffStrands i (some c) side false) T.layers j₀ 2 l + k) = 0)

include F hi hc hcol ha ha' hB hinside

/-- **The phases together**: the moves from the first state with the cup at the mark to the last
state beside the waiting cup are a scalar times the two chains and a map across the cut. -/
theorem exists_eq_smul_slidPhases {H : M.IsForeignSite m i c a' a (min posZ posW)}
    {hβ : IsPlanarWord (M.siteOffset m c (min posZ posW + 2) - M.siteOffset m c (min posZ posW))
      (M.siteOffset m c (min posZ posW + 2) - M.siteOffset m c (min posZ posW))
      (M.levelBand i (min posZ posW) (m i) (m c) (m c))}
    {hγ : IsPlanarWord H.site.siteWidth H.site.siteWidth'
      (M.ringWord m c a (min posZ posW) (M.detourBand m i c (min posZ posW)))}
    {hst : IsPassState (M.path c).length 1 false}
    {hsL : IsPassState (M.path c).length (M.path c).length false}
    {hst' : IsPassState (M.path i).length (M.path i).length false}
    {χ : H.turn.straddledArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hβ ⟶ H.turn.straddledArrow k hsL (fun l => qf
        (blockBottom (pushOffStrands i (some c) side false) T.layers l)) (fun l => qf (blockBottom
        (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hβ}
    (hχ : H.turn.IsStraddledChain k hβ (M.path c).length χ)
    {t : H.turn.straddledArrow k hsL (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hβ ⟶
      H.foreignArrow k H.site.passStart (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
          (some c) side false) T.layers l + 2)) 0 hγ}
    (ht : IsFreeLift (2 * (M.point i).1) 3 t)
    {χ' : H.foreignArrow k H.site.passStart (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶ H.foreignArrow k hst' (fun l => qf (blockBottom
        (pushOffStrands i (some c) side false) T.layers l)) (fun l => qf (blockBottom
        (pushOffStrands i (some c) side false) T.layers l + 2)) 0 hγ}
    (hχ' : H.IsForeignChain k hγ (M.path i).length χ')
    {P : ℕ → List TowerStage} {hP : ∀ p, towerAfter u.length (P p) = v.length}
    {G : ∀ p, towerArrow k u.length (P p) (hP p) ⟶ towerArrow k u.length (P (p + 1)) (hP (p + 1))}
    {n : ℕ}
    (hn : (markPieces M i c side j₀ d path 1 false).length + n =
      (detourPieces M i c side j₀ d path z (M.path i).length false).length)
    (hstates : ∀ p ≤ n, P p = levelTower u T'.layers (cableBase m')
      (grownMultiplicity T'.layers m' ((pushedWay M i (some c) side false j₀ d path z w c).take
        ((markPieces M i c side j₀ d path 1 false).length + p))) a qf)
    (hG : ∀ p < n, IsStageMove (2 * (((pushedWay M i (some c) side false j₀ d path z w
        c)[(markPieces M i c side j₀ d path 1 false).length
      + p]?).getD (0, 0)).1) _ _ (hP p) (hP (p + 1)) (G p))
    {θ : H.turn.straddledArrow k hst (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hβ ⟶ towerArrow k u.length (P 0) (hP 0)}
    {θ' : H.foreignArrow k hst' (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0 hγ ⟶ towerArrow k u.length (P n) (hP n)}
    (hθ : F.IsMarkCut M qf m' a 1 false H.turn hst θ)
    (hθ' : F.IsDetourCut M qf m' a (M.path i).length false H hγ hst' θ') :
    ∃ c₀ : k, θ ≫ seqComp (X := fun p => towerArrow k u.length (P p) (hP p)) G n =
      c₀ • ((χ ≫ t ≫ χ') ≫ θ') := by
  have hstd : IsPassState (M.path i).length 0 true := H.site.passStart
  have hpre := F.slidPieces_prefix M hi hc
  have hm := hpre.1 hsL
  have hd := hpre.2 hstd
  have hLc : 1 ≤ (M.path c).length := by have := M.one_lt_length_path c; omega
  have h₁ := (markPieces_one_prefix (M := M) (i := i) (side := side) (j₀ := j₀) (d := d)
    (path := path) hLc le_rfl).length_le
  have hd₀ : detourPieces M i c side j₀ d path z 0 true =
      markPieces M i c side j₀ d path (M.path c).length false ++
        [(blockBottom (pushOffStrands i (some c) side false) T.layers j₀ +
            (if z.2 then 0 else 1), d)] := by
    simp [detourPieces, passedPieces]
  have h₂ : (detourPieces M i c side j₀ d path z 0 true).length ≤
      (detourPieces M i c side j₀ d path z (M.path i).length false).length := by
    simp [detourPieces, passedPieces]
  have hlen := congrArg List.length hd₀
  simp only [List.length_append, List.length_singleton] at hlen
  obtain ⟨n₁, hn₁⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨n₃, hn₃⟩ := Nat.exists_eq_add_of_le h₂
  obtain rfl : n = n₁ + (1 + n₃) := by omega
  obtain ⟨θ₁, -, hθ₁⟩ := F.exists_isMarkCut (k := k) M hi hc hcol ha hLc hsL hinside hB H.turn hβ
    (hS := hP n₁) (by rw [hstates n₁ (by omega), ← hn₁, ← List.prefix_iff_eq_take.1 hm])
  obtain ⟨θ₂, -, hθ₂⟩ := F.exists_isDetourCut (k := k) M hi hc hcol ha ha' hstd hinside hB H hγ
    (hS := hP (n₁ + 1)) (by
      rw [hstates (n₁ + 1) (by omega),
        show (markPieces M i c side j₀ d path 1 false).length + (n₁ + 1) =
          (detourPieces M i c side j₀ d path z 0 true).length by omega,
        ← List.prefix_iff_eq_take.1 hd])
  obtain ⟨c₁, e₁⟩ := F.exists_eq_smul_markWay M hi hc hcol ha hB hinside hχ hm hn₁.symm
    (fun p hp => hstates p (by omega)) (fun p hp => hG p (by omega)) hθ hθ₁
  obtain ⟨mid, Ml, Mu, hs', hMl, -, hr⟩ := id hθ₂
  obtain ⟨c₂, e₂⟩ := F.exists_eq_smul_slidEntry M hi hc hcol ha hB
    (P := fun p => P (n₁ + p)) (hP := fun p => hP (n₁ + p)) (G := fun p => G (n₁ + p)) (n := 1)
    (lev := fun p => (((pushedWay M i (some c) side false j₀ d path z w c)[(markPieces M i c side j₀
        d path (M.path c).length false).length
      + p]?).getD (0, 0)).1)
    (fun p hp => by
      refine ⟨?_, ?_⟩
      · rw [hn₁, Nat.add_assoc]
        exact hG (n₁ + p) (by omega)
      · obtain ⟨x, hx, ex⟩ := exists_mem_getD_of_prefix (hd₀ ▸ hd) (p := p) (by simpa using hp)
        rw [List.mem_singleton] at hx
        rw [ex, hx]
        cases z.2 <;> simp)
    (hS := H.towerAfter_foreign hstd hγ (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l)) (fun l => qf (blockBottom (pushOffStrands i
        (some c) side false) T.layers l + 2)) 0) hθ₁ ha' hs' hMl hr (f := t)
    (by simpa [hi, hc] using ht)
  obtain ⟨c₃, e₃⟩ := F.exists_eq_smul_detour M hi hc hcol ha ha' hB hχ'
    (P := fun p => P (n₁ + (1 + p))) (hP := fun p => hP (n₁ + (1 + p)))
    (G := fun p => G (n₁ + (1 + p))) (n := n₃) hn₃.symm
    (fun p hp => by
      rw [hstates (n₁ + (1 + p)) (by omega),
        show (markPieces M i c side j₀ d path 1 false).length + (n₁ + (1 + p)) =
          (detourPieces M i c side j₀ d path z 0 true).length + p by omega])
    (fun p hp => by
      rw [show (detourPieces M i c side j₀ d path z 0 true).length + p =
        (markPieces M i c side j₀ d path 1 false).length + (n₁ + (1 + p)) by omega]
      exact hG (n₁ + (1 + p)) (by omega))
    (θ := θ₂) (θ' := θ') hθ₂ hθ'
  refine ⟨c₁ * c₂ * c₃, ?_⟩
  rw [seqComp_add (X := fun p => towerArrow k u.length (P p) (hP p)) G n₁,
    seqComp_add (X := fun p => towerArrow k u.length (P (n₁ + p)) (hP (n₁ + p)))
      (fun p => G (n₁ + p)) 1, ← Category.assoc θ, e₁, Linear.smul_comp, Category.assoc,
    ← Category.assoc θ₁, e₂, Linear.smul_comp, Linear.comp_smul, Category.assoc,
    e₃, Linear.comp_smul, Linear.comp_smul, smul_smul, smul_smul, Category.assoc, Category.assoc,
    mul_assoc]

end FoamCat.BandFrame

end
