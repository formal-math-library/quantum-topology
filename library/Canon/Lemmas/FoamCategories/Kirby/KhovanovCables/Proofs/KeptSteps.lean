/-
The movie of an annulus, with crossings and points that are kept.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.LocalMoveSpots
import Canon.Lemmas.FoamCategories.Kirby.Moves.Existence

/-!
# Isotopies of towers that keep spots

A local move of a homotopy equivalence is inverse to one of its inverse.  If the maps of each step
of a movie of towers keep some crossings and points in both directions, the composite of all steps
and its inverse are the classes of chain maps that keep them.

## Main definitions

* `FoamCat.IsStepSpot`: spots kept by one step.

## Main results

* `FoamCat.IsLocalMove.exists_inverse`: inverse local moves.
* `FoamCat.exists_isStretching_keeps_of_steps`: the composite.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n b : ℕ}

/-- A map to a complex from one whose number of points on top is renamed, seen from the latter. -/
def unrenameTop {b b' : ℕ} (q : b' = b) {X : TangleKom k (n + b)} {X' : TangleKom k (n + b')}
    (g : (castTop q X').1 ⟶ X.1) : X'.1 ⟶ (castTop q.symm X).1 := by
  subst q
  exact g

theorem Keeps.unrenameTop {b b' : ℕ} {q : b' = b} {X : TangleKom k (n + b)}
    {X' : TangleKom k (n + b')} {g : (castTop q X').1 ⟶ X.1} {s : Spot X} {s' : Spot X'}
    (h : Keeps g (s'.castTop q) s) : Keeps (FoamCat.unrenameTop q g) s' (s.castTop q.symm) := by
  subst q
  rw [Spot.castTop_rfl] at h ⊢
  exact h

/-- Its class is that of the other map. -/
theorem map_castTopMap_unrenameTop {b₁ b₂ : ℕ} (h₁ : b₁ = b) (h₂ : b₂ = b) (q : b₂ = b₁)
    {X : TangleKom k (n + b₁)} {X' : TangleKom k (n + b₂)}
    (Ψ : HomotopyEquiv X.1 (castTop q X').1) :
    toHtpy.map (castTopMap h₁ h₂ q Ψ.hom) ≫
        toHtpy.map (castTopMap h₂ h₁ q.symm (unrenameTop q Ψ.inv)) = 𝟙 _ ∧
      toHtpy.map (castTopMap h₂ h₁ q.symm (unrenameTop q Ψ.inv)) ≫
        toHtpy.map (castTopMap h₁ h₂ q Ψ.hom) = 𝟙 _ := by
  subst h₁ h₂
  exact ⟨(HomotopyCategory.isoOfHomotopyEquiv Ψ).hom_inv_id,
    (HomotopyCategory.isoOfHomotopyEquiv Ψ).inv_hom_id⟩

variable {pre post : List TowerStage} {s s' : TowerStage} {B B' : List TowerStage}
  {q : towerAfter (towerAfter n pre) (s' :: B') = towerAfter (towerAfter n pre) (s :: B)}
  {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}

theorem IsLocalMove.isLift_blockClass {c : ℕ} {Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} (h : IsLocalMove pre post Ψ f)
    (hB : towerAfter (towerAfter n pre) (s :: B) = c)
    (hB' : towerAfter (towerAfter n pre) (s' :: B') = c) :
    IsLift (hS := hS) (hS' := hS') pre.length (blockClass hB hB' q Ψ) f := by
  subst hB
  exact h.isLift

/-- **A local move of a homotopy equivalence is inverse to one of its inverse.** -/
theorem IsLocalMove.exists_inverse
    {Ψ : HomotopyEquiv (towerComplex k (towerAfter n pre) (s :: B)).1
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} (hf : IsLocalMove pre post Ψ.hom f) :
    ∃ g : towerObj k n S' hS' ⟶ towerObj k n S hS,
      IsLocalMove pre post (unrenameTop q Ψ.inv) g ∧ f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  obtain ⟨hpost, eS, eS', -⟩ := isLocalMove_iff.1 hf
  obtain ⟨g, hg⟩ : ∃ g : towerObj k n S' hS' ⟶ towerObj k n S hS,
      IsLocalMove pre post (unrenameTop q Ψ.inv) g :=
    ⟨_, isLocalMove_iff.2 ⟨(congrArg (towerAfter · post) q).trans hpost, eS', eS, rfl⟩⟩
  have h₁ := hf.isLift_blockClass rfl q
  have h₂ := hg.isLift_blockClass q rfl
  obtain ⟨e₁, e₂⟩ := map_castTopMap_unrenameTop rfl q q Ψ
  have e₁' : blockClass (k := k) rfl q q Ψ.hom ≫ blockClass q rfl q.symm (unrenameTop q Ψ.inv) =
      𝟙 (towerArrow k _ (s :: B) rfl) := e₁
  have e₂' : blockClass (k := k) q rfl q.symm (unrenameTop q Ψ.inv) ≫ blockClass rfl q q Ψ.hom =
      𝟙 (towerArrow k _ (s' :: B') q) := e₂
  exact ⟨g, hg, (h₁.comp h₂).eq (e₁' ▸ IsLift.id_lift eS rfl hpost),
    (h₂.comp h₁).eq (e₂' ▸ IsLift.id_lift eS' rfl hpost)⟩

/-- A homotopy equivalence of the three stages above `pre` and below `post` carries one spot of a
tower to another: both lie outside these stages at the same place, or its two maps keep them. -/
inductive IsStepSpot (pre post : List TowerStage) {x y z x' y' z' : TowerStage}
    {q : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z]}
    (Ψ : HomotopyEquiv (towerComplex k (towerAfter n pre) [x, y, z]).1
      (castTop q (towerComplex k (towerAfter n pre) [x', y', z'])).1) :
    ℕ × WordSpot → ℕ × WordSpot → Prop
  | below {j : ℕ} (s : WordSpot) : j < pre.length → IsStepSpot pre post Ψ (j, s) (j, s)
  | above {j : ℕ} (s : WordSpot) : pre.length + 3 ≤ j → j < pre.length + 3 + post.length →
      IsStepSpot pre post Ψ (j, s) (j, s)
  | block {i i' : ℕ} {s s' : WordSpot} : i ≤ 2 → i' ≤ 2 →
      Keeps Ψ.hom (towerSpot k _ [x, y, z] i s) ((towerSpot k _ [x', y', z'] i' s').castTop q) →
      Keeps Ψ.inv ((towerSpot k _ [x', y', z'] i' s').castTop q) (towerSpot k _ [x, y, z] i s) →
      IsStepSpot pre post Ψ (pre.length + i, s) (pre.length + i', s')

variable (k) in
/-- The spots of a tower. -/
abbrev towerSpotAt {S : List TowerStage} (h : towerAfter n S = b) (s : ℕ × WordSpot) :
    Spot (castTop h (towerComplex k n S)) :=
  (towerSpot k n S s.1 s.2).castTop h

/-- The isomorphism of two towers and its inverse are the classes of chain maps that keep some pairs
of spots. -/
def IsKeptIso {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    (σ : towerObj k n S hS ≅ towerObj k n S' hS') (R : ℕ × WordSpot → ℕ × WordSpot → Prop) : Prop :=
  ∃ (F : (castTop hS (towerComplex k n S)).1 ⟶ (castTop hS' (towerComplex k n S')).1)
    (G : (castTop hS' (towerComplex k n S')).1 ⟶ (castTop hS (towerComplex k n S)).1),
    σ.hom = (tangleClass k _).map F ∧ σ.inv = (tangleClass k _).map G ∧ ∀ s s', R s s' →
      Keeps F (towerSpotAt k hS s) (towerSpotAt k hS' s') ∧
        Keeps G (towerSpotAt k hS' s') (towerSpotAt k hS s)

theorem IsLocalMove.exists_isKeptIso {pre post : List TowerStage} {x y z x' y' z' : TowerStage}
    {q : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z]}
    {Ψ : HomotopyEquiv (towerComplex k (towerAfter n pre) [x, y, z]).1
      (castTop q (towerComplex k (towerAfter n pre) [x', y', z'])).1}
    {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerObj k n S hS ⟶ towerObj k n S' hS'} (hf : IsLocalMove pre post Ψ.hom f) :
    ∃ σ : towerObj k n S hS ≅ towerObj k n S' hS', σ.hom = f ∧
      IsKeptIso σ (IsStepSpot pre post Ψ) := by
  obtain ⟨g, hg, e₁, e₂⟩ := hf.exists_inverse
  obtain ⟨F, hF, h₁, h₂, h₃⟩ := hf.exists_keeps
  obtain ⟨G, hG, h₁', h₂', h₃'⟩ := hg.exists_keeps
  refine ⟨⟨f, g, e₁, e₂⟩, rfl, F, G, hF, hG, fun s s' h => ?_⟩
  cases h with
  | below s hj => exact ⟨h₁ _ hj s, h₁' _ hj s⟩
  | above s hj hj' =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hd := Nat.lt_of_add_lt_add_left hj'
    rw [Nat.add_assoc]
    exact ⟨h₂ _ hd s, h₂' _ hd s⟩
  | block hi hi' h h' => exact ⟨h₃ _ hi _ hi' _ _ h, h₃' _ hi' _ hi _ _ h'.unrenameTop⟩

variable (k) in
/-- **Isotopies of one segment after another that keep spots**, composed. -/
theorem exists_isStretching_keeps_of_steps {P : List (ℕ × ℕ)} {S : ℕ → List TowerStage}
    (h : ∀ p, towerAfter n (S p) = b) {ι : Type} (X : ℕ → ι → ℕ × WordSpot)
    (hS : ∀ p (hp : p < P.length), ∃ (pre post : List TowerStage) (x y z x' y' z' : TowerStage)
      (_ : S p = pre ++ x :: y :: z :: post) (_ : S (p + 1) = pre ++ x' :: y' :: z' :: post)
      (hB : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z]),
      pre.length = 2 * (P[p]).1 ∧ AreIsotopic (towerAfter n pre) [x, y, z] [x', y', z'] ∧
        ∃ Ψ : HomotopyEquiv (towerComplex k (towerAfter n pre) [x, y, z]).1
          (castTop hB (towerComplex k (towerAfter n pre) [x', y', z'])).1,
          ∀ c, IsStepSpot pre post Ψ (X p c) (X (p + 1) c))
    (hS' : ∀ p, P.length ≤ p → S (p + 1) = S p) :
    ∃ φ : ∀ p, towerObj k n _ (h 0) ≅ towerObj k n _ (h p), IsStretching P h φ ∧
      IsKeptIso (φ P.length) fun s s' => ∃ c, X 0 c = s ∧ X P.length c = s' := by
  have step : ∀ p, ∃ σ : towerObj k n _ (h p) ≅ towerObj k n _ (h (p + 1)), p < P.length →
      IsIsotopyMove (junctionPosition (P.getD p (0, 0)).1) σ.hom ∧
        IsKeptIso σ fun s s' => ∃ c, X p c = s ∧ X (p + 1) c = s' := fun p => by
    rcases lt_or_ge p P.length with hp | hp
    · obtain ⟨pre, post, x, y, z, x', y', z', e, e', hB, hpre, hw, Ψ, hΨ⟩ := hS p hp
      have hpost : towerAfter (towerAfter (towerAfter n pre) [x, y, z]) post = b := by
        rw [← towerAfter_append, ← towerAfter_append]
        exact e ▸ h p
      obtain ⟨f, hf⟩ : ∃ f : towerObj k n _ (h p) ⟶ towerObj k n _ (h (p + 1)),
          IsLocalMove pre post Ψ.hom f := ⟨_, isLocalMove_iff.2 ⟨hpost, e, e', rfl⟩⟩
      have hf' : IsIsotopyMove pre.length f :=
        ⟨pre, post, x, y, z, x', y', z', hB, Ψ, rfl, hw, hf⟩
      obtain ⟨σ, rfl, F, G, hF, hG, hX⟩ := hf.exists_isKeptIso
      refine ⟨σ, fun _ => ⟨by simpa [hpre, hp] using hf', F, G, hF, hG, ?_⟩⟩
      rintro _ _ ⟨c, rfl, rfl⟩
      exact hX _ _ (hΨ c)
    · exact ⟨eqToIso (towerObj_congr (hS' p hp).symm _ _), fun h => absurd h hp.not_gt⟩
  choose σ hσ using step
  let φ : ∀ p, towerObj k n _ (h 0) ≅ towerObj k n _ (h p) :=
    fun p => p.rec (Iso.refl _) fun p φ => φ ≪≫ σ p
  refine ⟨φ, ⟨rfl, fun p hp => ?_⟩, ?_⟩
  · convert (hσ p hp).1 using 1
    exact Iso.inv_hom_id_assoc _ _
  · have key : ∀ N ≤ P.length, IsKeptIso (φ N) fun s s' => ∃ c, X 0 c = s ∧ X N c = s' := by
      intro N hN
      induction N with
      | zero =>
        refine ⟨𝟙 _, 𝟙 _, ((tangleClass k _).map_id _).symm, ((tangleClass k _).map_id _).symm, ?_⟩
        rintro _ _ ⟨c, rfl, rfl⟩
        exact ⟨Keeps.id _, Keeps.id _⟩
      | succ N ih =>
        obtain ⟨F, G, hF, hG, hX⟩ := ih (Nat.le_of_succ_le hN)
        obtain ⟨-, F', G', hF', hG', hX'⟩ := hσ N hN
        refine ⟨F ≫ F', G' ≫ G, ?_, ?_, ?_⟩
        · rw [Functor.map_comp, ← hF, ← hF']
          rfl
        · rw [Functor.map_comp, ← hG, ← hG']
          rfl
        · rintro _ _ ⟨c, rfl, rfl⟩
          obtain ⟨h₁, h₂⟩ := hX _ _ ⟨c, rfl, rfl⟩
          obtain ⟨h₃, h₄⟩ := hX' _ _ ⟨c, rfl, rfl⟩
          exact ⟨h₁.comp h₃, h₄.comp h₂⟩
    exact key _ le_rfl

end FoamCat

end
