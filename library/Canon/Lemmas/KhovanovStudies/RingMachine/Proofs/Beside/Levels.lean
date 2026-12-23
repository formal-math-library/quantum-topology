/-
Over a commutative ring: products on levels beside each other.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.BesideLevels
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Value
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.LevelFamily.Product
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Beside.Balls

/-!
# Over a commutative ring: products on levels beside each other

The statements of
`Canon.Lemmas.FurtherProofs.LasagnaAlgebra.BesideLevels`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as
`negOnePow`.

## Main definitions and results

* `pathMap_beside`: **Paths act factor by factor.**
* `mul_one_one`: the classes of empty links multiply to that of their union.
* `levelMul_beside_left`: **An insertion left of the plane on a level.**
* `levelMul_beside_right`: **An insertion right of the plane on a level.**
-/

open Set Metric
open Lasagna Lasagna.GlTwo FloerLinks

noncomputable section

open FurtherProofs.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {W W₁ W₂ : LevelFamily Q} {O : Set Q}

variable {k : Type} [CommRing k] {A : SpaceTheory k} {P : SplitProduct A}
  {Bp : BallProduct A}

/-- **Paths act factor by factor.** -/
theorem pathMap_beside (hU : W.IsUnion W₁ W₂ O) {γ : ℝ → Q} (hγ : ∀ t, γ t ∈ O)
    (hneg : ∀ t x, (γ t, x) ∈ W₁.carrier → x 0 < 0)
    (hpos : ∀ t x, (γ t, x) ∈ W₂.carrier → 0 < x 0)
    (hW : W.IsTransversal γ) (h₁ : W₁.IsTransversal γ) (h₂ : W₂.IsTransversal γ)
    {q₀ q₁ : Q} (e₀ : γ 0 = q₀) (e₁ : γ 1 = q₁) (r₀ : W.IsRegular q₀) (r₁ : W.IsRegular q₁)
    {L L' K K' M M' : SpaceLink} (hL : W₁.IsLevelLink q₀ L) (hL' : W₁.IsLevelLink q₁ L')
    (hK : W₂.IsLevelLink q₀ K) (hK' : W₂.IsLevelLink q₁ K') (hM : W.IsLevelLink q₀ M)
    (hM' : W.IsLevelLink q₁ M') (h : IsSeparated L K) (h' : IsSeparated L' K')
    (hj : W.IsLevelLink q₀ (L.join K h)) (hj' : W.IsLevelLink q₁ (L'.join K' h'))
    {a b c : ℤ} (e : a + b = c) (x : A.space L a) (y : A.space K b) :
    A.pathMap hW (by rwa [e₀]) (by rwa [e₁]) c (A.relabel r₀ hj hM c (P.mul h e x y)) =
      A.relabel r₁ hj' hM' c
        (P.mul h' e (A.pathMap h₁ (L := L) (M := L') (by rwa [e₀]) (by rwa [e₁]) a x)
          (A.pathMap h₂ (L := K) (M := K') (by rwa [e₀]) (by rwa [e₁]) b y)) := by
  subst e₀ e₁
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism h₁ hL hL'
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism h₂ hK hK'
  obtain ⟨T, hT⟩ := LevelFamily.exists_pathCobordism hW hj hj'
  have key := P.mul_natural' h h' 0 S S' T
    (fun z hz => hneg z.2 z.1 ((Set.ext_iff.1 hS.1 z).1 hz))
    (fun z hz => hpos z.2 z.1 ((Set.ext_iff.1 hS'.1 z).1 hz))
    (hU.isUnionOf hγ h₁ h₂ hS hS' hT) e x y
  rw [A.pathMap_eq h₁ hL hL' hS, A.pathMap_eq h₂ hK hK' hS', ← LinearMap.comp_apply,
    A.pathMap_comp_relabel hW r₀ hj hM hM', ← A.relabel_comp_pathMap hW r₁ hj hj' hM',
    LinearMap.comp_apply, A.pathMap_eq hW hj hj' hT, key]

/-- The classes of empty links multiply to that of their union. -/
theorem mul_one_one (hone : ∀ (L : SpaceLink) (hL : L.1 = 0), Bp.one L hL = P.one L hL)
    {L K : SpaceLink} (hL : L.1 = 0) (hK : K.1 = 0) (h : IsSeparated L K)
    (hLK : (L.join K h).1 = 0) :
    P.mul h (add_zero (0 : ℤ)) (Bp.one L hL) (Bp.one K hK) = Bp.one (L.join K h) hLK := by
  obtain rfl := SpaceLink.eq_of_empty hL hK
  obtain ⟨C, hC, hmap⟩ : ∃ C : Knot.LinkCobordism L.2 (L.join L h).2, IsProductOver C ∧
      A.map C 0 (P.one L hL) = P.one (L.join L h) hLK := by
    suffices ∀ (N : SpaceLink) (hN : N.1 = 0), L = N → ∃ C : Knot.LinkCobordism L.2 N.2,
        IsProductOver C ∧ A.map C 0 (P.one L hL) = P.one N hN from
      this _ hLK (SpaceLink.eq_of_empty hL hLK)
    rintro _ hN rfl
    exact ⟨Knot.LinkCobordism.cylinder L.2, fun t x => Iff.rfl, by rw [A.map_cylinder']; rfl⟩
  rw [hone _ hL, hone _ hLK, ← hmap]
  exact P.one_mul' hL h (add_zero 0) C hC _

omit [FiniteDimensional ℝ Q] in
/-- **An insertion left of the plane on a level.** -/
theorem levelMul_beside_left (hP : RefinesSplit Bp P) {q : Q} (r : W.IsRegular q)
    {L₀ L₁ K M : SpaceLink} {o : R3} {ρ : ℝ} (h₀ : ∀ x ∈ L₀.2.carrier, x 0 < 0)
    (h₁ : ∀ x ∈ L₁.2.carrier, 0 < x 0) (ho : ∀ x ∈ closedBall o ρ, x 0 < 0)
    (h : IsSeparated L₀ L₁) (hs : IsBallSplit (L₀.join L₁ h) K o ρ) (hs₀ : IsBallSplit L₀ K o ρ)
    (h' : IsSeparated (L₀.insert K hs₀) L₁) (hi : W.IsLevelLink q ((L₀.join L₁ h).insert K hs))
    (hj : W.IsLevelLink q ((L₀.insert K hs₀).join L₁ h')) (hM : W.IsLevelLink q M)
    {a b c ab ac d : ℤ} (hab : a + b = ab) (hac : a + c = ac) (e₁ : ab + c = d) (e₂ : ac + b = d)
    (x : A.space L₀ a) (y : A.space L₁ b) (z : A.space K c) :
    Bp.levelMul hs r hi hM e₁ (P.mul h hab x y) z =
      (negOnePow k ((b * c))) • A.relabel r hj hM d (P.mul h' e₂ (Bp.mul hs₀ hac x z) y) := by
  obtain ⟨C, hC⟩ := LevelFamily.exists_pathCobordism r.isTransversal_const hi hj
  have hprod : IsProductOver C := fun t x => by
    rw [hC.1]
    exact (Set.ext_iff.1 hi.1 x).symm
  rw [← map_smul, ← insert_join_left hP h₀ h₁ ho h hs hs₀ h' C hprod hab hac e₁ e₂ x y z,
    BallProduct.levelMul_apply,
    ← LinearMap.congr_fun (A.relabel_relabel r hi hj hM d), LinearMap.comp_apply]
  congr 1
  exact LinearMap.congr_fun (A.pathMap_eq r.isTransversal_const hi hj hC d) _

omit [FiniteDimensional ℝ Q] in
/-- **An insertion right of the plane on a level.** -/
theorem levelMul_beside_right (hP : RefinesSplit Bp P) {q : Q} (r : W.IsRegular q)
    {L₀ L₁ K M : SpaceLink} {o : R3} {ρ : ℝ} (h₀ : ∀ x ∈ L₀.2.carrier, x 0 < 0)
    (h₁ : ∀ x ∈ L₁.2.carrier, 0 < x 0) (ho : ∀ x ∈ closedBall o ρ, 0 < x 0)
    (h : IsSeparated L₀ L₁) (hs : IsBallSplit (L₀.join L₁ h) K o ρ) (hs₁ : IsBallSplit L₁ K o ρ)
    (h' : IsSeparated L₀ (L₁.insert K hs₁)) (hi : W.IsLevelLink q ((L₀.join L₁ h).insert K hs))
    (hj : W.IsLevelLink q (L₀.join (L₁.insert K hs₁) h')) (hM : W.IsLevelLink q M)
    {a b c ab bc d : ℤ} (hab : a + b = ab) (hbc : b + c = bc) (e₁ : ab + c = d) (e₂ : a + bc = d)
    (x : A.space L₀ a) (y : A.space L₁ b) (z : A.space K c) :
    Bp.levelMul hs r hi hM e₁ (P.mul h hab x y) z =
      A.relabel r hj hM d (P.mul h' e₂ x (Bp.mul hs₁ hbc y z)) := by
  obtain ⟨C, hC⟩ := LevelFamily.exists_pathCobordism r.isTransversal_const hi hj
  have hprod : IsProductOver C := fun t x => by
    rw [hC.1]
    exact (Set.ext_iff.1 hi.1 x).symm
  rw [← insert_join_right hP h₀ h₁ ho h hs hs₁ h' C hprod hab hbc e₁ e₂ x y z,
    BallProduct.levelMul_apply,
    ← LinearMap.congr_fun (A.relabel_relabel r hi hj hM d), LinearMap.comp_apply]
  congr 1
  exact LinearMap.congr_fun (A.pathMap_eq r.isTransversal_const hi hj hC d) _

end KhovanovStudies.RingMachine

end
