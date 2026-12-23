/-
The maps of annuli between parallels exist.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.AnnulusSteps
import Canon.Lemmas.FoamCategories.Kirby.Moves.CircleMoves

/-!
# Maps of annuli between parallels

Along every way once around a component the movie of an annulus between two of its parallels has
a map: a small circle is born, isotopies stretch it, and a saddle joins its ends; or backwards.

## Main results

* `FoamCat.exists_isAnnulusBirth`, `FoamCat.exists_isAnnulusDeath`.
-/

open CategoryTheory BarNatan Diagram.Layered
open TemperleyLiebB (Diagram)

noncomputable section

namespace FoamCat

open PlanarPiece TangleMarking

section Gap

variable {k : Type} [CommRing k] {n j : ℕ}

/-- A gap between two turnbacks has no crossings. -/
theorem isPlanarWord_gap (hj : j ≤ n) : IsPlanarWord (n + 2) (n + 2) [.cap j, .cup j] :=
  ⟨⟨Nat.add_le_add_right hj 2, hj, trivial⟩, rfl, rfl⟩

/-- The smoothing of a gap between two turnbacks. -/
theorem hasSmoothing_gap (hj : j ≤ n) : HasSmoothing k (n + 2) [.cap j, .cup j]
    ((Diagram.capAt j hj).comp (Diagram.cupAt j hj)) 0 :=
  (HasSmoothing.cap hj).snoc_cup hj

/-- Straight strands and a gap are apart by a saddle. -/
theorem isApart_gap (hj : j ≤ n) : IsApart (-1) (Diagram.id (n + 2)) 0
    ((Diagram.capAt j hj).comp (Diagram.cupAt j hj)) 0 := by
  obtain ⟨hne, ⟨x, x', h⟩, y, y', h'⟩ := hook_above hj (Diagram.id (n + 2)) fun e => by cases e
  rw [Diagram.id_comp] at hne h h'
  exact isApart_of_agreesOffArcs hne h h'

end Gap

variable {r : ℕ} {a : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r)

/-- The towers of the movie have the ends of the diagram. -/
theorem towerAfter_movieTower (ha : a ≤ m i) (δ : ℤ) :
    ∀ p, towerAfter u.length (M.movieTower t m i a δ p) = v.length
  | 0 => by
    obtain ⟨pre, post, h, q, -, -, hc, hd⟩ := exists_circle_cut M t m i a δ
    rw [hd, towerAfter_append, towerAfter_append, ← M.towerAfter_colourTower t m, hc,
      towerAfter_append, towerAfter_append]
    rfl
  | p + 1 => by
    rcases lt_or_ge p (M.path i).length with hp | hp
    · obtain ⟨pre, post, x, y, z, x', y', z', h, h', hB, -⟩ :=
        exists_annulus_step M t m i ℤ ha hp δ
      have e : ∀ x y z : TowerStage, pre ++ x :: y :: z :: post = pre ++ ([x, y, z] ++ post) :=
        fun _ _ _ => rfl
      rw [← towerAfter_movieTower ha δ p, h, h', e, e, towerAfter_append, towerAfter_append, hB,
        ← towerAfter_append, ← towerAfter_append]
    · rw [movieTower_last M (hp.trans (Nat.le_succ p)), ← movieTower_last M hp]
      exact towerAfter_movieTower ha δ p

section Maps

variable (k : Type) [CommRing k]

/-- **Isotopies of one segment after another**, composed. -/
theorem exists_isStretching_of_steps {P : List (ℕ × ℕ)} {n b : ℕ} {S : ℕ → List TowerStage}
    (h : ∀ p, towerAfter n (S p) = b)
    (hS : ∀ p (hp : p < P.length), ∃ (pre post : List TowerStage) (x y z x' y' z' : TowerStage)
      (_ : S p = pre ++ x :: y :: z :: post) (_ : S (p + 1) = pre ++ x' :: y' :: z' :: post)
      (hB : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z]),
      pre.length = 2 * (P[p]).1 ∧ AreIsotopic (towerAfter n pre) [x, y, z] [x', y', z'] ∧
        Nonempty (HomotopyEquiv (towerComplex k (towerAfter n pre) [x, y, z]).1
          (castTop hB (towerComplex k (towerAfter n pre) [x', y', z'])).1))
    (hS' : ∀ p, P.length ≤ p → S (p + 1) = S p) :
    ∃ φ : ∀ p, towerObj k n _ (h 0) ≅ towerObj k n _ (h p), IsStretching P h φ := by
  have step : ∀ p, ∃ σ : towerObj k n _ (h p) ≅ towerObj k n _ (h (p + 1)),
      p < P.length → IsIsotopyMove (junctionPosition (P.getD p (0, 0)).1) σ.hom := fun p => by
    rcases lt_or_ge p P.length with hp | hp
    · obtain ⟨pre, post, x, y, z, x', y', z', e, e', hB, hpre, hw, ⟨Ψ⟩⟩ := hS p hp
      have hpost : towerAfter (towerAfter (towerAfter n pre) [x, y, z]) post = b := by
        rw [← towerAfter_append, ← towerAfter_append]
        exact e ▸ h p
      obtain ⟨f, hf⟩ : ∃ f : towerObj k n _ (h p) ⟶ towerObj k n _ (h (p + 1)),
          IsIsotopyMove pre.length f := ⟨_, pre, post, x, y, z, x', y', z', hB, Ψ, rfl, hw,
        isLocalMove_iff.2 ⟨hpost, e, e', rfl⟩⟩
      obtain ⟨g, h₁, h₂⟩ := (isIsotopyMove_iff.1 hf).1.isIso
      refine ⟨⟨f, g, h₁, h₂⟩, fun _ => ?_⟩
      simpa [hpre, hp] using hf
    · exact ⟨eqToIso (towerObj_congr (hS' p hp).symm _ _), fun h => absurd h hp.not_gt⟩
  choose σ hσ using step
  refine ⟨fun p => p.rec (Iso.refl _) fun p φ => φ ≪≫ σ p, rfl, fun p hp => ?_⟩
  convert hσ p hp using 1
  exact Iso.inv_hom_id_assoc _ _

/-- **The isotopies that stretch a small circle** along a component exist. -/
theorem exists_isStretching (ha : a ≤ m i) (δ : ℤ)
    (h : ∀ p, towerAfter u.length (M.movieTower t m i a δ p) = v.length) :
    ∃ φ : ∀ p, towerObj k u.length _ (h 0) ≅ towerObj k u.length _ (h p),
      IsStretching (M.path i) h φ :=
  exists_isStretching_of_steps k h (fun _ hp => exists_annulus_step M t m i k ha hp δ)
    fun p hp => by rw [movieTower_last M hp, movieTower_last M (hp.trans (Nat.le_succ p))]

variable [Nontrivial k]

/-- **A small circle is born and dies** at the marked point. -/
theorem exists_isMorseMove_circle (ha : a ≤ m i) (δ : ℤ)
    (hX : towerAfter u.length (M.colourTower t m) = v.length)
    (hY : towerAfter u.length (M.movieTower t m i a δ 0) = v.length) :
    (δ = -1 → ∃ f : towerObj k u.length _ hX ⟶ towerObj k u.length _ hY,
      ∃ g, IsMorseMove (junctionPosition (M.point i).1) [] [.cup g, .cap g] f) ∧
    (δ = 1 → ∃ f : towerObj k u.length _ hY ⟶ towerObj k u.length _ hX,
      ∃ g, IsMorseMove (junctionPosition (M.point i).1) [.cup g, .cap g] [] f) := by
  obtain ⟨pre, post, h, q, hl, hm, e, e'⟩ := exists_circle_cut M t m i a δ
  have hg := markedPlace_add_le M m i (c := 0) ha rfl
  have hpost : towerAfter (markStrands T m (M.point i).1).sum post = v.length := by
    rwa [e, towerAfter_append, hm, towerAfter_append] at hX
  rw [junctionPosition, ← hl]
  constructor
  · rintro rfl
    obtain ⟨f, hf⟩ := exists_isMorseMove (k := k) (hS := hX) (hS' := hY) (isPlanarWord_nil _)
      (isPlanarWord_circle hg) (HasSmoothing.nil _) (hasSmoothing_circle hg)
      (by simpa using isApart_birth _ 0 1) hm hpost e e'
    exact ⟨f, _, hf⟩
  · rintro rfl
    obtain ⟨f, hf⟩ := exists_isMorseMove (k := k) (hS := hY) (hS' := hX) (isPlanarWord_circle hg)
      (isPlanarWord_nil _) (hasSmoothing_circle hg) (HasSmoothing.nil _)
      (by simpa using isApart_birth _ 1 0) hm hpost e' e
    exact ⟨f, _, hf⟩

/-- **Saddles open and close a gap** at the marked point. -/
theorem exists_isMorseMove_gap (ha : a ≤ m i) (δ : ℤ)
    (hX : towerAfter u.length (M.colourTower t (addTwo m i)) = v.length)
    (hY : towerAfter u.length (M.movieTower t m i a δ (M.path i).length) = v.length) :
    (δ = 1 → ∃ f : towerObj k u.length _ hX ⟶ towerObj k u.length _ hY,
      ∃ g, IsMorseMove (junctionPosition (M.point i).1) [] [.cap g, .cup g] f) ∧
    (δ = -1 → ∃ f : towerObj k u.length _ hY ⟶ towerObj k u.length _ hX,
      ∃ g, IsMorseMove (junctionPosition (M.point i).1) [.cap g, .cup g] [] f) := by
  obtain ⟨pre, post, h, q, hl, hm, e, e'⟩ := exists_gap_cut M t m i a δ le_rfl
  have hg := markedPlace_add_le M (addTwo m i) i (c := 2) ha (by simp [addTwo])
  have hpost : towerAfter (markStrands T (addTwo m i) (M.point i).1).sum post = v.length := by
    rwa [e, towerAfter_append, hm, towerAfter_append] at hX
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hg)
  rw [hn] at hm hpost hg
  have hg := Nat.le_of_add_le_add_right hg
  rw [junctionPosition, ← hl]
  constructor
  · rintro rfl
    obtain ⟨f, hf⟩ := exists_isMorseMove (k := k) (hS := hX) (hS' := hY) (isPlanarWord_nil _)
      (isPlanarWord_gap hg) (HasSmoothing.nil _) (hasSmoothing_gap hg)
      (by simpa using isApart_gap hg) hm hpost e e'
    exact ⟨f, _, hf⟩
  · rintro rfl
    obtain ⟨f, hf⟩ := exists_isMorseMove (k := k) (hS := hY) (hS' := hX) (isPlanarWord_gap hg)
      (isPlanarWord_nil _) (hasSmoothing_gap hg) (HasSmoothing.nil _)
      (by simpa using (isApart_gap hg).symm) hm hpost e' e
    exact ⟨f, _, hf⟩

/-- **An annulus born between two parallels has a map.** -/
theorem exists_isAnnulusBirth (ha : a ≤ m i)
    (hX : towerAfter u.length (M.colourTower t m) = v.length)
    (hY : towerAfter u.length (M.colourTower t (addTwo m i)) = v.length) :
    ∃ f : towerObj k u.length _ hX ⟶ towerObj k u.length _ hY,
      IsAnnulusBirth M t t m (addTwo m i) i a hX hY f := by
  have h := towerAfter_movieTower M t m i ha (-1)
  obtain ⟨φ, hφ⟩ := exists_isStretching M t m i k ha (-1) h
  obtain ⟨b, hb⟩ := (exists_isMorseMove_circle M t m i k ha (-1) hX (h 0)).1 rfl
  obtain ⟨s, hs⟩ := (exists_isMorseMove_gap M t m i k ha (-1) hY (h _)).2 rfl
  exact ⟨_, ha, rfl, rfl, h, φ, b, s, hb, hφ, hs, rfl⟩

/-- **An annulus dying between two parallels has a map.** -/
theorem exists_isAnnulusDeath (ha : a ≤ m i)
    (hY : towerAfter u.length (M.colourTower t (addTwo m i)) = v.length)
    (hX : towerAfter u.length (M.colourTower t m) = v.length) :
    ∃ f : towerObj k u.length _ hY ⟶ towerObj k u.length _ hX,
      IsAnnulusDeath M t t (addTwo m i) m i a hY hX f := by
  have h := towerAfter_movieTower M t m i ha 1
  obtain ⟨φ, hφ⟩ := exists_isStretching M t m i k ha 1 h
  obtain ⟨s, hs⟩ := (exists_isMorseMove_gap M t m i k ha 1 hY (h _)).1 rfl
  obtain ⟨d, hd⟩ := (exists_isMorseMove_circle M t m i k ha 1 hX (h 0)).2 rfl
  exact ⟨_, ha, rfl, rfl, h, φ, s, d, hs, hφ, hd, rfl⟩

end Maps

end FoamCat

end
