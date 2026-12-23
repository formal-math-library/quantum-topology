import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.MovedWalls

/-!
# Manifolds with singularities moved by collar maps

Collar maps with smooth inverses, one for each stratum, that agree on the walls carry a manifold
with singularities to a manifold with singularities: strata, identifications of the walls, collars
and corners.

## Main results

* `FurtherNotions.LinkBundle.isCollared_image`, `FurtherNotions.LinkBundle.isNested_image`: collars and
  corners, with a width that does not depend on the manifold beyond its own.
* `FurtherNotions.LinkBundle.isStratified_image`: the moved manifold.
-/

open CobordismSingularities HigherBord Set

open scoped ContDiff

noncomputable section

namespace FurtherNotions.LinkBundle

variable {n l m R k : ℕ} {ε : ℝ}

/-- A map of vectors with a left inverse at two vectors of a family separates them. -/
theorem eq_of_familyMap_eq {S T : PointVector → PointVector} {s s' : FamilyVector n l}
    (h : S (T (s.1.1, s.2.1)) = (s.1.1, s.2.1)) (h' : S (T (s'.1.1, s'.2.1)) = (s'.1.1, s'.2.1))
    (he : familyMap T s = familyMap T s') : s = s' := by
  have h1 : T (s.1.1, s.2.1) = T (s'.1.1, s'.2.1) :=
    Prod.ext (congrArg (fun s => s.1.1) he :) (congrArg (fun s => s.2.1) he :)
  have h2 : (s.1.1, s.2.1) = (s'.1.1, s'.2.1) := h.symm.trans ((congrArg S h1).trans h')
  exact Prod.ext (Prod.ext (congrArg Prod.fst h2 :) (congrArg (fun s => s.1.2) he :))
    (Prod.ext (congrArg Prod.snd h2 :) (congrArg (fun s => s.2.2) he :))

/-- The coordinates of the vectors that an identification of a wall gives. -/
theorem coords_of_mem_wall {i : ℕ} {D : Set (FamilyVector n l × PointVector)}
    {W : Set (WallGraph n l)} (h : IsWallMap k i D W) {w : WallGraph n l} (hw : w ∈ W) :
    w.1 ∈ D ∧ (stratumCoords k (i + 1)).indicator w.2.1 = w.1.1.1.1 ∧
      (stratumCoords k (i + 1)).indicator w.2.2 = w.1.1.2.1 ∧ w.2.1 (radialCoord k i) = 0 := by
  obtain ⟨ι, rfl, -, -, hcoord, -⟩ := h
  obtain ⟨p, hp, rfl⟩ := hw
  exact ⟨hp, (hcoord p hp).1, (hcoord p hp).2.1, (hcoord p hp).2.2.1⟩

variable {X : StructuredShape n k} {η η' : (Fin n → ℝ) × ExtSimplex l → ℝ}

/-- **The moved collar**: its width is the lesser of that of the collar and that of the map. -/
theorem isCollared_image {i : Fin k} {j : Fin ((i : ℕ) + 1)} {G : Set (X.Graph i.succ l)}
    {Gj : Set (X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l)} {W : Set (WallGraph n l)}
    (h : X.IsCollared i j η G Gj W) (hη : ∀ q, η' q ≤ η q ∧ η' q ≤ ε) (hε : 0 < ε) (hR : k ≤ R)
    {φ φ' ψ : (Fin R → ℝ) → Fin R → ℝ} (hψ : Differentiable ℝ ψ) (hcol : IsCollarMap k ε ψ)
    (hinv : ∀ z ∈ G, vectorMap φ' (vectorMap φ (z.1.1.1, z.1.2.1)) = (z.1.1.1, z.1.2.1))
    (hinvW : ∀ w ∈ W, vectorMap φ' (vectorMap φ (w.1.1.1.1, w.1.1.2.1)) =
      (w.1.1.1.1, w.1.1.2.1))
    (hrad : ∀ w ∈ W, w.2.1 (radialCoord k i) = 0) :
    X.IsCollared i j η' ((fun z => (familyMap (vectorMap φ) z.1, z.2)) '' G)
      ((fun z => (familyMap (vectorMap ψ) z.1, z.2)) '' Gj)
      (wallMap (vectorMap φ) (vectorMap ψ) '' W) := by
  have hr : radialCoord k i < k := by
    unfold radialCoord
    have := i.isLt
    omega
  have hmove : ∀ w ∈ W, ∀ a b : ℝ, 0 ≤ a → a < ε →
      vectorMap ψ (Pi.single (radialCoord k i) a + w.2.1, Pi.single (radialCoord k i) b + w.2.2) =
        (Pi.single (radialCoord k i) a + (vectorMap ψ w.2).1,
          Pi.single (radialCoord k i) b + (vectorMap ψ w.2).2) := fun w hw a b ha ha' =>
    hcol.vectorMap_add hψ hR hr b (by rwa [hrad w hw, abs_zero])
      (by rwa [hrad w hw, add_zero, abs_of_nonneg ha])
  intro z hz
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩
    have hz₀r : z₀.1.1.1 (radialCoord k i) < η' z₀.1.1.2 := by
      rw [← (hcol.vectorMap_keep hψ hR (z₀.1.1.1, z₀.1.2.1) hr).1]
      exact hz
    obtain ⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩ :=
      (h z₀ (hz₀r.trans_le (hη _).1)).1 hz₀
    have ha' : a < ε := by
      refine lt_of_eq_of_lt ?_ (hz₀r.trans_le (hη _).2)
      have hp0 : p.1 (radialCoord k i) = 0 := hrad _ hp
      rw [h1]
      simp [hp0]
    have hm := hmove _ hp a b ha ha'
    have hpos : ((z₀.1.1.1, z₀.1.2.1) : PointVector) =
        (Pi.single (radialCoord k i) a + p.1, Pi.single (radialCoord k i) b + p.2) := by
      rw [h1, h2]
    refine ⟨_, ⟨zS, hS, rfl⟩, zE, hE, vectorMap ψ p, ⟨_, hp, rfl⟩, a, b, ha, hv,
      Prod.ext ?_ (congrArg Prod.snd h1 :), Prod.ext ?_ (congrArg Prod.snd h2 :), h3⟩
    · show (vectorMap ψ (z₀.1.1.1, z₀.1.2.1)).1 = _
      rw [hpos, hm]
    · show (vectorMap ψ (z₀.1.1.1, z₀.1.2.1)).2 = _
      rw [hpos, hm]
  · rintro ⟨_, ⟨zS, hS, rfl⟩, zE, hE, p, ⟨w, hw, he⟩, a, b, ha, hv, h1, h2, h3⟩
    have hwS : w.1.1 = zS.1 := eq_of_familyMap_eq (hinvW w hw) (hinv zS hS)
      (congrArg (fun w => w.1.1) he)
    have hwE : w.1.2 = zE.1.1 := congrArg (fun w => w.1.2) he
    have hwp : vectorMap ψ w.2 = p := congrArg Prod.snd he
    have hrp : p.1 (radialCoord k i) = 0 := by
      rw [← hwp, (hcol.vectorMap_keep hψ hR w.2 hr).1, hrad w hw]
    have ha' : a < η' zS.1.1.2 := by
      have h4 : z.1.1.1 (radialCoord k i) = a := by
        rw [h1]
        simp [hrp]
      have h5 : z.1.1.2 = zS.1.1.2 := by
        rw [h1]
        rfl
      rw [← h4, ← h5]
      exact hz
    have hm := hmove w hw a b ha (ha'.trans_le (hη _).2)
    have hw' : ((zS.1, zE.1.1), w.2) ∈ W := by
      rw [← hwS, ← hwE]
      exact hw
    refine ⟨(((Pi.single (radialCoord k i) a + w.2.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + w.2.2, zS.1.2.2)), zE.2), (h _ ?_).2
        ⟨zS, hS, zE, hE, w.2, hw', a, b, ha, hv, rfl, rfl, rfl⟩, ?_⟩
    · refine lt_of_eq_of_lt ?_ (ha'.trans_le (hη _).1)
      simp [hrad w hw]
    · refine Prod.ext (Prod.ext (Prod.ext ?_ (congrArg Prod.snd h1 :).symm)
        (Prod.ext ?_ (congrArg Prod.snd h2 :).symm)) h3.symm
      · show (vectorMap ψ (Pi.single (radialCoord k i) a + w.2.1,
          Pi.single (radialCoord k i) b + w.2.2)).1 = z.1.1.1
        rw [hm, h1, hwp]
      · show (vectorMap ψ (Pi.single (radialCoord k i) a + w.2.1,
          Pi.single (radialCoord k i) b + w.2.2)).2 = z.1.2.1
        rw [hm, h2, hwp]

/-- **The moved corner**: its width is the lesser of that of the corner and that of the maps. -/
theorem isNested_image {i : Fin k} {i' : Fin (i : ℕ)} {j : Fin ((i' : ℕ) + 1)}
    {G : Set (X.Graph i.succ l)} {Wij Wii' Wi'j : Set (WallGraph n l)}
    {D D' : Set (FamilyVector n l × PointVector)}
    (h : X.IsNested i i' j η G Wij Wii' Wi'j) (hη : ∀ q, η' q ≤ η q ∧ η' q ≤ ε) (hR : k ≤ R)
    (hWii' : IsWallMap k i D Wii') (hWi'j : IsWallMap k i' D' Wi'j)
    {φ φ' χ χ' ψ : (Fin R → ℝ) → Fin R → ℝ} (hχ : Differentiable ℝ χ)
    (hχcol : IsCollarMap k ε χ) (hχ' : Differentiable ℝ χ') (hχ'col : IsCollarMap k ε χ')
    (hψ : Differentiable ℝ ψ) (hcol : IsCollarMap k ε ψ)
    (hinv : ∀ z ∈ G, vectorMap φ' (vectorMap φ (z.1.1.1, z.1.2.1)) = (z.1.1.1, z.1.2.1))
    (hinvW : ∀ w ∈ Wii', vectorMap φ' (vectorMap φ (w.1.1.1.1, w.1.1.2.1)) =
      (w.1.1.1.1, w.1.1.2.1))
    (hinvχ : ∀ w ∈ Wii', vectorMap χ' (vectorMap χ w.2) = w.2)
    (hinvW' : ∀ w ∈ Wi'j, vectorMap χ' (vectorMap χ (w.1.1.1.1, w.1.1.2.1)) =
      (w.1.1.1.1, w.1.1.2.1)) :
    X.IsNested i i' j η' ((fun z => (familyMap (vectorMap φ) z.1, z.2)) '' G)
      (wallMap (vectorMap φ) (vectorMap ψ) '' Wij) (wallMap (vectorMap φ) (vectorMap χ) '' Wii')
      (wallMap (vectorMap χ) (vectorMap ψ) '' Wi'j) := by
  have hii' := i'.isLt
  have hik := i.isLt
  have hr : radialCoord k i < k := by
    unfold radialCoord
    omega
  have hr' : radialCoord k i' < k := by
    unfold radialCoord
    omega
  have hrr' : radialCoord k i ≠ radialCoord k i' := by
    unfold radialCoord
    omega
  rintro _ ⟨zS, hS, rfl⟩ eS heS y e' p p' a a' b b' ha ha1 ha' ha'1 hv ⟨w, hw, he⟩ ⟨v, hv', he'⟩ hp'
  obtain ⟨-, -, -, hw0⟩ := coords_of_mem_wall hWii' hw
  obtain ⟨-, hv1, -, hv0⟩ := coords_of_mem_wall hWi'j hv'
  have hwS : w.1.1 = zS.1 := eq_of_familyMap_eq (hinvW w hw) (hinv zS hS)
    (congrArg (fun w => w.1.1) he)
  have hwE : w.1.2 = eS.1.1 := congrArg (fun w => w.1.2) he
  have ha2 : a < ε := ha1.trans_le (hη _).2
  have ha'2 : a' < ε := ha'1.trans_le (hη _).2
  have hε : 0 < ε := ha.trans_lt ha2
  have hr0 : ((vectorMap χ w.2).1 (radialCoord k i) : ℝ) = 0 := by
    rw [(hχcol.vectorMap_keep hχ hR w.2 hr).1, hw0]
  have hχw := hχcol.vectorMap_add hχ hR hr b (y := w.2) (by rwa [hw0, abs_zero])
    (show |a + w.2.1 (radialCoord k i)| < ε by rwa [hw0, add_zero, abs_of_nonneg ha])
  have hχ'w := hχ'col.vectorMap_add hχ' hR hr b (y := vectorMap χ w.2) (by rwa [hr0, abs_zero])
    (show |a + (vectorMap χ w.2).1 (radialCoord k i)| < ε by
      rwa [hr0, add_zero, abs_of_nonneg ha])
  rw [hinvχ w hw] at hχ'w
  obtain ⟨hsrc, rfl⟩ : familyMap (vectorMap χ) v.1.1 =
      (((Pi.single (radialCoord k i) a + (vectorMap χ w.2).1, zS.1.1.2),
        (Pi.single (radialCoord k i) b + (vectorMap χ w.2).2, zS.1.2.2)) : FamilyVector n l) ∧
        v.1.2 = e' := by
    obtain rfl : vectorMap χ w.2 = y := congrArg Prod.snd he
    exact ⟨congrArg (fun w => w.1.1) he', congrArg (fun w => w.1.2) he'⟩
  have hs : v.1.1 = ((Pi.single (radialCoord k i) a + w.2.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + w.2.2, zS.1.2.2)) := by
    refine eq_of_familyMap_eq (T := vectorMap χ) (hinvW' v hv')
      ((congrArg (vectorMap χ') hχw).trans hχ'w) (hsrc.trans ?_)
    exact Prod.ext (Prod.ext (congrArg Prod.fst hχw :).symm rfl)
      (Prod.ext (congrArg Prod.snd hχw :).symm rfl)
  have hvr : v.2.1 (radialCoord k i) = a := by
    have hmem : radialCoord k i ∈ stratumCoords k (i' + 1) := Or.inl (by
      unfold radialCoord
      omega)
    have h1 := congrFun hv1 (radialCoord k i)
    rw [Set.indicator_of_mem hmem, hs] at h1
    rw [h1]
    simp [hw0]
  have key := h zS hS eS heS w.2 v.1.2 v.2 p' a a' b b' ha (ha1.trans_le (hη _).1) ha'
    (ha'1.trans_le (hη _).1) hv (by rw [← hwS, ← hwE]; exact hw) (by rw [← hs]; exact hv') hp'
  refine ⟨_, key, Prod.ext rfl ?_⟩
  obtain rfl : vectorMap ψ v.2 = p := congrArg Prod.snd he'
  have h1 := hcol.vectorMap_add hψ hR hr' b' (y := v.2) (by rwa [hv0, abs_zero])
    (show |a' + v.2.1 (radialCoord k i')| < ε by rwa [hv0, add_zero, abs_of_nonneg ha'])
  have h2 : (Pi.single (radialCoord k i') a' + v.2.1 : ℕ → ℝ) (radialCoord k i) = a := by
    rw [Pi.add_apply, Pi.single_eq_of_ne hrr', zero_add, hvr]
  have h3 := hcol.vectorMap_add hψ hR hr (-b)
    (y := (Pi.single (radialCoord k i') a' + v.2.1, Pi.single (radialCoord k i') b' + v.2.2))
    (show |(Pi.single (radialCoord k i') a' + v.2.1 : ℕ → ℝ) (radialCoord k i)| < ε by
      rwa [h2, abs_of_nonneg ha])
    (show |-a + (Pi.single (radialCoord k i') a' + v.2.1 : ℕ → ℝ) (radialCoord k i)| < ε by
      rwa [h2, neg_add_cancel, abs_zero])
  rw [h1, Pi.single_neg, Pi.single_neg] at h3
  show vectorMap ψ (Pi.single (radialCoord k i') a' + v.2.1 - Pi.single (radialCoord k i) a,
    Pi.single (radialCoord k i') b' + v.2.2 - Pi.single (radialCoord k i) b) = _
  rw [sub_eq_neg_add, sub_eq_neg_add, h3, ← sub_eq_neg_add, ← sub_eq_neg_add]

/-- The walls over a moved stratum are those of the stratum, moved. -/
theorem wallDomain_image (T : PointVector → PointVector) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set (X.Graph i.succ l)) :
    X.wallDomain i j ((fun z => (familyMap T z.1, z.2)) '' G) =
      (fun p => (familyMap T p.1, p.2)) '' X.wallDomain i j G := by
  ext p
  constructor
  · rintro ⟨_, ⟨zS, hS, rfl⟩, zE, hE, hp, rfl⟩
    exact ⟨_, ⟨zS, hS, zE, hE, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨zS, hS, zE, hE, hp, rfl⟩, rfl⟩
    exact ⟨_, ⟨zS, hS, rfl⟩, zE, hE, hp, rfl⟩

/-- **A manifold with singularities moved by collar maps** is one, when the maps have smooth
inverses on its vectors, keep the coordinates of the strata and agree on the walls in the
coordinates of the deeper stratum. -/
theorem isStratified_image {K : Fin n → ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)}
    (h : X.IsStratified I G W) (hε : 0 < ε) (hR : k ≤ R)
    {ψ ψ' : Fin (k + 1) → (Fin R → ℝ) → Fin R → ℝ} (hψ : ∀ j, ContDiff ℝ ∞ (ψ j))
    (hψ' : ∀ j, ContDiff ℝ ∞ (ψ' j)) (hcol : ∀ j, IsCollarMap k ε (ψ j))
    (hcol' : ∀ j, IsCollarMap k ε (ψ' j))
    (hinv : ∀ j β, ∀ z ∈ G j β,
      vectorMap (ψ' j) (vectorMap (ψ j) (z.1.1.1, z.1.2.1)) = (z.1.1.1, z.1.2.1))
    (hcoord : ∀ j β, ∀ z ∈ G j β, ∀ p ∉ stratumCoords k (j : ℕ),
      (vectorMap (ψ j) (z.1.1.1, z.1.2.1)).1 p = 0 ∧
        (vectorMap (ψ j) (z.1.1.1, z.1.2.1)).2 p = 0)
    (hinvW : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m), ∀ w ∈ W i j β,
      vectorMap (ψ' (j.castLE (Nat.succ_le_succ i.isLt.le)))
        (vectorMap (ψ (j.castLE (Nat.succ_le_succ i.isLt.le))) w.2) = w.2)
    (hproj : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m), ∀ w ∈ W i j β,
      (stratumCoords k ((i : ℕ) + 1)).indicator
          (vectorMap (ψ (j.castLE (Nat.succ_le_succ i.isLt.le))) w.2).1 =
        (vectorMap (ψ i.succ) (w.1.1.1.1, w.1.1.2.1)).1 ∧
      (stratumCoords k ((i : ℕ) + 1)).indicator
          (vectorMap (ψ (j.castLE (Nat.succ_le_succ i.isLt.le))) w.2).2 =
        (vectorMap (ψ i.succ) (w.1.1.1.1, w.1.1.2.1)).2) :
    X.IsStratified I (fun j β => (fun z => (familyMap (vectorMap (ψ j)) z.1, z.2)) '' G j β)
      fun i j β => wallMap (vectorMap (ψ i.succ))
        (vectorMap (ψ (j.castLE (Nat.succ_le_succ i.isLt.le)))) '' W i j β := by
  have hd : ∀ j, Differentiable ℝ (ψ j) := fun j => (hψ j).differentiable (by simp)
  have hsrc : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m), ∀ w ∈ W i j β,
      vectorMap (ψ' i.succ) (vectorMap (ψ i.succ) (w.1.1.1.1, w.1.1.2.1)) =
        (w.1.1.1.1, w.1.1.2.1) := by
    intro i j β w hw
    obtain ⟨⟨zS, hS, zE, -, -, he⟩, -⟩ := coords_of_mem_wall (h.2.2.1 i j β) hw
    rw [he]
    exact hinv _ β zS hS
  have hrad : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m), ∀ w ∈ W i j β,
      w.2.1 (radialCoord k i) = 0 := fun i j β w hw =>
    (coords_of_mem_wall (h.2.2.1 i j β) hw).2.2.2
  refine ⟨fun j => isBundleStratum_familyMap (h.1 j) (Nat.sub_le _ _) hR hε (hψ j) (hcol j)
    (hinv j), ?_, fun i j β => ?_, fun i j β => ?_, fun i i' j β => ?_⟩
  · rintro j β _ ⟨z, hz, rfl⟩ p hp
    exact hcoord j β z hz p hp
  · rw [wallDomain_image]
    refine isWallMap_wallMap (h.2.2.1 i j β) i.isLt hR (hψ' i.succ) (hψ _) (hcol _) ?_
      (hinvW i j β) (hproj i j β)
    rintro _ ⟨zS, hS, zE, -, -, rfl⟩
    exact hinv _ β zS hS
  · obtain ⟨η, hη, hpos, hc⟩ := h.2.2.2.1 i j β
    exact ⟨fun q => min (η q) ε, hη.inf continuousOn_const, fun q hq => lt_min (hpos q hq) hε,
      isCollared_image hc (fun q => ⟨min_le_left _ _, min_le_right _ _⟩) hε hR (hd _) (hcol _)
        (hinv _ β) (hsrc i j β) (hrad i j β)⟩
  · obtain ⟨η, hη, hpos, hc⟩ := h.2.2.2.2 i i' j β
    exact ⟨fun q => min (η q) ε, hη.inf continuousOn_const, fun q hq => lt_min (hpos q hq) hε,
      isNested_image hc (fun q => ⟨min_le_left _ _, min_le_right _ _⟩) hR (h.2.2.1 i i'.succ β)
        (h.2.2.1 (i'.castLE i.isLt.le) j β) (hd _) (hcol _) ((hψ' _).differentiable (by simp))
        (hcol' _) (hd _) (hcol _) (hinv _ β) (hsrc i i'.succ β) (hinvW i i'.succ β)
        (hsrc (i'.castLE i.isLt.le) j β)⟩

end FurtherNotions.LinkBundle
