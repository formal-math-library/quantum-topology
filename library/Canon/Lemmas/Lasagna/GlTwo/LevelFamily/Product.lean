/-
Products of classes of two parts of a level.
-/
import Canon.Lemmas.Lasagna.GlTwo.BallProduct
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Agree
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Profile
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Reparam

/-!
# Products at a level

When the union of a link and a link in a ball outside it parametrises a level, the ball product
gives a product into the homology of that level.  Paths move it, a union of families separated by a
moving ball being given; it does not depend on the ball; two balls apart commute with the Koszul
sign, and a ball inside another associates.

## Main definitions and results

* `BallProduct.levelMul`: the product.
* `BallProduct.levelMul_natural`, `BallProduct.levelMul_radius`;
* `BallProduct.levelMul_one`, `BallProduct.levelMul_comm`, `BallProduct.levelMul_assoc`;
* `BallProduct.levelMul_one_right`: the empty link on the other side.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.BallProduct

open LevelFamily (IsUnion)

variable {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A) {Q : Type*}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {W W₁ W₂ W₃ W₁₂ W₁₃ W₂₃ : LevelFamily Q} {O O' : Set Q} {q : Q}
  {L K M L' K' M' : SpaceLink} {o : R3} {ρ : ℝ} {a b c : ℤ}

/-- The product into the homology of a level link. -/
def levelMul (hs : IsBallSplit L K o ρ) (hq : W.IsRegular q)
    (hLK : W.IsLevelLink q (L.insert K hs)) (hM : W.IsLevelLink q M) (e : a + b = c) :
    A.space L a →ₗ[k] A.space K b →ₗ[k] A.space M c :=
  (B.mul hs e).compr₂ (A.relabel hq hLK hM c)

theorem levelMul_apply (hs : IsBallSplit L K o ρ) (hq : W.IsRegular q)
    (hLK : W.IsLevelLink q (L.insert K hs)) (hM : W.IsLevelLink q M) (e : a + b = c)
    (x : A.space L a) (y : A.space K b) :
    B.levelMul hs hq hLK hM e x y = A.relabel hq hLK hM c (B.mul hs e x y) := rfl

/-- Changing the link of the level changes the product by the comparison. -/
theorem relabel_levelMul (hs : IsBallSplit L K o ρ) (hq : W.IsRegular q)
    (hLK : W.IsLevelLink q (L.insert K hs)) (hM : W.IsLevelLink q M)
    (hM' : W.IsLevelLink q M') (e : a + b = c) (x : A.space L a) (y : A.space K b) :
    A.relabel hq hM hM' c (B.levelMul hs hq hLK hM e x y) = B.levelMul hs hq hLK hM' e x y :=
  LinearMap.congr_fun (A.relabel_relabel hq hLK hM hM' c) (B.mul hs e x y)

/-- The centre may be named differently. -/
theorem levelMul_centre {o' : R3} (ho : o = o') (hs : IsBallSplit L K o ρ)
    (hs' : IsBallSplit L K o' ρ) (hq : W.IsRegular q) (hLK : W.IsLevelLink q (L.insert K hs))
    (hLK' : W.IsLevelLink q (L.insert K hs')) (hM : W.IsLevelLink q M) (e : a + b = c) :
    B.levelMul hs hq hLK hM e = B.levelMul hs' hq hLK' hM e := by
  subst ho
  rfl

variable [FiniteDimensional ℝ Q]

/-- Families that agree have one product. -/
theorem levelMul_agree (h : W.AgreeOn W₁ O) (hq : q ∈ O) (hs : IsBallSplit L K o ρ)
    (r : W.IsRegular q) (r₁ : W₁.IsRegular q) (hLK : W.IsLevelLink q (L.insert K hs))
    (hLK₁ : W₁.IsLevelLink q (L.insert K hs)) (hM : W.IsLevelLink q M)
    (hM₁ : W₁.IsLevelLink q M) (e : a + b = c) :
    B.levelMul hs r hLK hM e = B.levelMul hs r₁ hLK₁ hM₁ e := by
  rw [levelMul, levelMul, SpaceTheory.relabel, SpaceTheory.relabel,
    h.pathMap_eq A (fun _ => hq) r.isTransversal_const r₁.isTransversal_const hLK hM hLK₁ hM₁ c]

/-- A split parametrisation of a union parametrises its level. -/
theorem isLevelLink_insert (hU : IsUnion W W₁ W₂ O) (hq : q ∈ O) (r₁ : W₁.IsRegular q)
    (r₂ : W₂.IsRegular q) (hL : W₁.IsLevelLink q L) (hK : W₂.IsLevelLink q K)
    (hs : IsBallSplit L K o ρ) : W.IsLevelLink q (L.insert K hs) :=
  hU.isLevelLink_append hq r₁ r₂ hL hK hs.disjoint

omit [FiniteDimensional ℝ Q] in
/-- A level split by a ball. -/
theorem isBallSplit (hL : W₁.IsLevelLink q L) (hK : W₂.IsLevelLink q K) (hρ : 0 < ρ)
    (hout : ∀ x, (q, x) ∈ W₁.carrier → x ∉ Metric.closedBall o ρ)
    (hin : ∀ x, (q, x) ∈ W₂.carrier → x ∈ Metric.ball o ρ) : IsBallSplit L K o ρ :=
  ⟨fun x hx => hin x ((Set.ext_iff.1 hK.1 x).1 hx),
    Set.disjoint_left.2 fun x hx => hout x ((Set.ext_iff.1 hL.1 x).1 hx), hρ⟩

/-- **Paths move products.**  Along a path in `O` a moving ball contains the second part and
misses the first. -/
theorem levelMul_natural (hU : IsUnion W W₁ W₂ O) {γ : ℝ → Q} (hγ : ∀ t, γ t ∈ O)
    (hW : W.IsTransversal γ) (h₁ : W₁.IsTransversal γ) (h₂ : W₂.IsTransversal γ) {oF : ℝ → R3}
    {ρF : ℝ → ℝ} (ho : ContDiff ℝ ∞ oF) (hρ : ContDiff ℝ ∞ ρF) {o₁ : R3} {ρ₁ : ℝ}
    (hends : ∃ ε > 0, (∀ t < ε, oF t = o ∧ ρF t = ρ) ∧ ∀ t > 1 - ε, oF t = o₁ ∧ ρF t = ρ₁)
    (hpos : ∀ t, 0 < ρF t)
    (hout : ∀ t x, (γ t, x) ∈ W₁.carrier → x ∉ Metric.closedBall (oF t) (ρF t))
    (hin : ∀ t x, (γ t, x) ∈ W₂.carrier → x ∈ Metric.ball (oF t) (ρF t))
    {q₀ q₁ : Q} (e₀ : γ 0 = q₀) (e₁ : γ 1 = q₁)
    (hL : W₁.IsLevelLink q₀ L) (hL' : W₁.IsLevelLink q₁ L')
    (hK : W₂.IsLevelLink q₀ K) (hK' : W₂.IsLevelLink q₁ K')
    (hs : IsBallSplit L K o ρ) (hs' : IsBallSplit L' K' o₁ ρ₁)
    (hq₀ : W.IsRegular q₀) (hq₁ : W.IsRegular q₁)
    (hLK : W.IsLevelLink q₀ (L.insert K hs)) (hLK' : W.IsLevelLink q₁ (L'.insert K' hs'))
    (hM : W.IsLevelLink q₀ M) (hM' : W.IsLevelLink q₁ M') (e : a + b = c)
    (x : A.space L a) (y : A.space K b) :
    A.pathMap hW (by rwa [e₀]) (by rwa [e₁]) c (B.levelMul hs hq₀ hLK hM e x y) =
      B.levelMul hs' hq₁ hLK' hM' e (A.pathMap h₁ (L := L) (M := L') (by rwa [e₀]) (by rwa [e₁]) a x)
        (A.pathMap h₂ (L := K) (M := K') (by rwa [e₀]) (by rwa [e₁]) b y) := by
  subst e₀ e₁
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism h₁ hL hL'
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism h₂ hK hK'
  obtain ⟨T, hT⟩ := LevelFamily.exists_pathCobordism hW hLK hLK'
  have key := B.mul_natural' oF ρF ho hρ hs hs' S S' T hends hpos
    (fun z hz => hout z.2 z.1 ((Set.ext_iff.1 hS.1 z).1 hz))
    (fun z hz => hin z.2 z.1 ((Set.ext_iff.1 hS'.1 z).1 hz))
    (hU.isUnionOf hγ h₁ h₂ hS hS' hT) e x y
  rw [A.pathMap_eq h₁ hL hL' hS, A.pathMap_eq h₂ hK hK' hS', levelMul_apply, levelMul_apply,
    ← LinearMap.comp_apply, A.pathMap_comp_relabel hW hq₀ hLK hM hM',
    ← A.relabel_comp_pathMap hW hq₁ hLK hLK' hM', LinearMap.comp_apply, A.pathMap_eq hW hLK hLK' hT,
    key]

/-- Changes of the parametrisations of both parts and of the radius of the ball. -/
theorem levelMul_radius (hU : IsUnion W W₁ W₂ O) (hq : q ∈ O) (r₁ : W₁.IsRegular q)
    (r₂ : W₂.IsRegular q) {ρ' : ℝ} (hL : W₁.IsLevelLink q L) (hL' : W₁.IsLevelLink q L')
    (hK : W₂.IsLevelLink q K) (hK' : W₂.IsLevelLink q K')
    (hs : IsBallSplit L K o ρ) (hs' : IsBallSplit L' K' o ρ') (hqW : W.IsRegular q)
    (hLK : W.IsLevelLink q (L.insert K hs)) (hLK' : W.IsLevelLink q (L'.insert K' hs'))
    (hM : W.IsLevelLink q M) (e : a + b = c) (x : A.space L a) (y : A.space K b) :
    B.levelMul hs' hqW hLK' hM e (A.relabel r₁ hL hL' a x) (A.relabel r₂ hK hK' b y) =
      B.levelMul hs hqW hLK hM e x y := by
  have out₁ : ∀ x, (q, x) ∈ W₁.carrier → ρ < dist x o ∧ ρ' < dist x o := fun x hx =>
    ⟨not_le.1 (Set.disjoint_left.1 hs.2.1 ((Set.ext_iff.1 hL.1 x).2 hx)),
      not_le.1 (Set.disjoint_left.1 hs'.2.1 ((Set.ext_iff.1 hL'.1 x).2 hx))⟩
  have in₂ : ∀ x, (q, x) ∈ W₂.carrier → dist x o < ρ ∧ dist x o < ρ' := fun x hx =>
    ⟨hs.1 ((Set.ext_iff.1 hK.1 x).2 hx), hs'.1 ((Set.ext_iff.1 hK'.1 x).2 hx)⟩
  have hr : ∀ t, restProfile t ∈ Icc (0 : ℝ) 1 := restProfile_mem_Icc
  have key := B.levelMul_natural hU (γ := fun _ => q) (fun _ => hq) hqW.isTransversal_const
    r₁.isTransversal_const r₂.isTransversal_const (oF := fun _ => o)
    (ρF := fun t => ρ + restProfile t * (ρ' - ρ)) contDiff_const
    (contDiff_const.add (contDiff_restProfile.mul contDiff_const)) (o₁ := o) (ρ₁ := ρ')
    ⟨1 / 8, by norm_num, fun t ht => ⟨rfl, by simp [restProfile_of_le ht.le]⟩,
      fun t ht => ⟨rfl, by simp [restProfile_of_ge (show 7 / 8 ≤ t by linarith)]⟩⟩
    (fun t => (convex_Ioi (0 : ℝ)).add_smul_sub_mem hs.2.2 hs'.2.2 (hr t))
    (fun t x hx h => not_le.2 ((convex_Iio (dist x o)).add_smul_sub_mem (out₁ x hx).1 (out₁ x hx).2
      (hr t)) (Metric.mem_closedBall.1 h))
    (fun t x hx => Metric.mem_ball.2
      ((convex_Ioi (dist x o)).add_smul_sub_mem (in₂ x hx).1 (in₂ x hx).2 (hr t)))
    rfl rfl hL hL' hK hK' hs hs' hqW hqW hLK hLK' hM hM e x y
  exact key.symm.trans (LinearMap.congr_fun (A.pathMap_const hqW hM c) _)

omit [FiniteDimensional ℝ Q] in
/-- A product with the empty link is a change of parametrisation. -/
theorem levelMul_one (hL : L.1 = 0) (hs : IsBallSplit L K o ρ) (hq : W.IsRegular q)
    (hLK : W.IsLevelLink q (L.insert K hs)) (hK : W.IsLevelLink q K) (hM : W.IsLevelLink q M)
    (hc : 0 + c = c) (y : A.space K c) :
    B.levelMul hs hq hLK hM hc (B.one L hL) y = A.relabel hq hK hM c y := by
  obtain ⟨C, hC⟩ := LevelFamily.exists_pathCobordism hq.isTransversal_const hK hLK
  have hprod : IsProductOver C := fun t x => by
    rw [hC.1]
    exact (Set.ext_iff.1 hK.1 x).symm
  rw [levelMul_apply, B.one_mul' hL hs hc C hprod y,
    ← A.pathMap_eq hq.isTransversal_const hK hLK hC]
  exact LinearMap.congr_fun (A.relabel_relabel hq hK hLK hM c) y

/-- A product of a product, on the link inserted twice. -/
theorem levelMul_insert (hU : IsUnion W W₁₂ W₃ O) (hq : q ∈ O) (r₁₂ : W₁₂.IsRegular q)
    (r₃ : W₃.IsRegular q) (hs : IsBallSplit L K o ρ) (h₁₂ : W₁₂.IsLevelLink q (L.insert K hs))
    {N : SpaceLink} {o' : R3} {ρ' : ℝ} (hN : W₃.IsLevelLink q N) (hM : W₁₂.IsLevelLink q M)
    (hsM : IsBallSplit M N o' ρ') (hsI : IsBallSplit (L.insert K hs) N o' ρ')
    (hqW : W.IsRegular q) (hMN : W.IsLevelLink q (M.insert N hsM)) (hM' : W.IsLevelLink q M')
    {d ab : ℤ} (e : a + b = ab) (e₁ : ab + d = c) (x : A.space L a) (y : A.space K b)
    (z : A.space N d) :
    B.levelMul hsM hqW hMN hM' e₁ (B.levelMul hs r₁₂ h₁₂ hM e x y) z =
      A.relabel hqW (isLevelLink_insert hU hq r₁₂ r₃ h₁₂ hN hsI) hM' c
        (B.mul hsI e₁ (B.mul hs e x y) z) := by
  have h := B.levelMul_radius hU hq r₁₂ r₃ h₁₂ hM hN hN hsI hsM hqW
    (isLevelLink_insert hU hq r₁₂ r₃ h₁₂ hN hsI) hMN hM' e₁ (B.mul hs e x y) z
  rw [show A.relabel r₃ hN hN d z = z from LinearMap.congr_fun (A.pathMap_const r₃ hN d) z] at h
  exact h

/-- **Balls apart commute with the Koszul sign.** -/
theorem levelMul_comm (hU : IsUnion W W₁₂ W₃ O) (hU' : IsUnion W W₁₃ W₂ O') (hq : q ∈ O)
    (hq' : q ∈ O')
    (r₁₂ : W₁₂.IsRegular q) (r₃ : W₃.IsRegular q) (r₁₃ : W₁₃.IsRegular q)
    (r₂ : W₂.IsRegular q) (hqW : W.IsRegular q) {K₃ M₁₂ M₁₃ : SpaceLink} {o' : R3} {ρ' : ℝ}
    (hK : W₂.IsLevelLink q K) (hK₃ : W₃.IsLevelLink q K₃)
    (s₂ : IsBallSplit L K o ρ) (s₃ : IsBallSplit L K₃ o' ρ')
    (h₁₂ : W₁₂.IsLevelLink q (L.insert K s₂)) (h₁₃ : W₁₃.IsLevelLink q (L.insert K₃ s₃))
    (hM₁₂ : W₁₂.IsLevelLink q M₁₂) (hM₁₃ : W₁₃.IsLevelLink q M₁₃)
    (t₃ : IsBallSplit M₁₂ K₃ o' ρ') (t₂ : IsBallSplit M₁₃ K o ρ)
    (hdisj : Disjoint (Metric.closedBall o ρ) (Metric.closedBall o' ρ'))
    (hMW : W.IsLevelLink q (M₁₂.insert K₃ t₃)) (hMW' : W.IsLevelLink q (M₁₃.insert K t₂))
    (hM : W.IsLevelLink q M) {d ab ad : ℤ} (e : a + b = ab) (e' : a + d = ad)
    (e₁ : ab + d = c) (e₂ : ad + b = c) (x : A.space L a) (y : A.space K b)
    (z : A.space K₃ d) :
    B.levelMul t₃ hqW hMW hM e₁ (B.levelMul s₂ r₁₂ h₁₂ hM₁₂ e x y) z =
      ((-1 : k) ^ (b * d)) •
        B.levelMul t₂ hqW hMW' hM e₂ (B.levelMul s₃ r₁₃ h₁₃ hM₁₃ e' x z) y := by
  have u₃ : IsBallSplit (L.insert K s₂) K₃ o' ρ' :=
    ⟨t₃.1, by rw [h₁₂.1, ← hM₁₂.1]; exact t₃.2.1, t₃.2.2⟩
  have u₂ : IsBallSplit (L.insert K₃ s₃) K o ρ :=
    ⟨t₂.1, by rw [h₁₃.1, ← hM₁₃.1]; exact t₂.2.1, t₂.2.2⟩
  have I₁ := isLevelLink_insert hU hq r₁₂ r₃ h₁₂ hK₃ u₃
  have I₂ := isLevelLink_insert hU' hq' r₁₃ r₂ h₁₃ hK u₂
  obtain ⟨C, hC⟩ := LevelFamily.exists_pathCobordism hqW.isTransversal_const I₁ I₂
  have hprod : IsProductOver C := fun t x => by
    rw [hC.1]
    exact (Set.ext_iff.1 I₁.1 x).symm
  rw [B.levelMul_insert hU hq r₁₂ r₃ s₂ h₁₂ hK₃ hM₁₂ t₃ u₃ hqW hMW hM e e₁,
    B.levelMul_insert hU' hq' r₁₃ r₂ s₃ h₁₃ hK hM₁₃ t₂ u₂ hqW hMW' hM e' e₂,
    ← LinearMap.congr_fun (A.relabel_relabel hqW I₁ I₂ hM c) (B.mul u₃ e₁ (B.mul s₂ e x y) z),
    LinearMap.comp_apply, ← map_smul]
  congr 1
  exact (LinearMap.congr_fun (A.pathMap_eq hqW.isTransversal_const I₁ I₂ hC c) _).trans
    (B.mul_comm' s₂ s₃ u₃ u₂ hdisj C hprod e e' e₁ e₂ x y z)

/-- **A ball inside another associates.** -/
theorem levelMul_assoc (hU : IsUnion W W₁₂ W₃ O) (hU' : IsUnion W W₁ W₂₃ O') (hq : q ∈ O)
    (hq' : q ∈ O')
    (r₁₂ : W₁₂.IsRegular q) (r₃ : W₃.IsRegular q) (r₁ : W₁.IsRegular q)
    (r₂₃ : W₂₃.IsRegular q) (hqW : W.IsRegular q) {K₃ M₁₂ M₂₃ : SpaceLink} {o' : R3} {ρ' : ℝ}
    (hL : W₁.IsLevelLink q L) (hK₃ : W₃.IsLevelLink q K₃)
    (s₂ : IsBallSplit L K o ρ) (s₃ : IsBallSplit K K₃ o' ρ')
    (h₁₂ : W₁₂.IsLevelLink q (L.insert K s₂)) (h₂₃ : W₂₃.IsLevelLink q (K.insert K₃ s₃))
    (hM₁₂ : W₁₂.IsLevelLink q M₁₂) (hM₂₃ : W₂₃.IsLevelLink q M₂₃)
    (t₃ : IsBallSplit M₁₂ K₃ o' ρ') (t₂ : IsBallSplit L M₂₃ o ρ)
    (hsub : Metric.closedBall o' ρ' ⊆ Metric.ball o ρ)
    (hMW : W.IsLevelLink q (M₁₂.insert K₃ t₃)) (hMW' : W.IsLevelLink q (L.insert M₂₃ t₂))
    (hM : W.IsLevelLink q M) {d ab bd : ℤ} (e : a + b = ab) (e' : b + d = bd)
    (e₁ : ab + d = c) (e₂ : a + bd = c) (x : A.space L a) (y : A.space K b) (z : A.space K₃ d) :
    B.levelMul t₃ hqW hMW hM e₁ (B.levelMul s₂ r₁₂ h₁₂ hM₁₂ e x y) z =
      B.levelMul t₂ hqW hMW' hM e₂ x (B.levelMul s₃ r₂₃ h₂₃ hM₂₃ e' y z) := by
  have u₃ : IsBallSplit (L.insert K s₂) K₃ o' ρ' :=
    ⟨t₃.1, by rw [h₁₂.1, ← hM₁₂.1]; exact t₃.2.1, t₃.2.2⟩
  have u₂ : IsBallSplit L (K.insert K₃ s₃) o ρ :=
    ⟨by rw [h₂₃.1, ← hM₂₃.1]; exact t₂.1, t₂.2.1, t₂.2.2⟩
  have I₁ := isLevelLink_insert hU hq r₁₂ r₃ h₁₂ hK₃ u₃
  have I₂ := isLevelLink_insert hU' hq' r₁ r₂₃ hL h₂₃ u₂
  obtain ⟨C, hC⟩ := LevelFamily.exists_pathCobordism hqW.isTransversal_const I₁ I₂
  have hprod : IsProductOver C := fun t x => by
    rw [hC.1]
    exact (Set.ext_iff.1 I₁.1 x).symm
  rw [B.levelMul_insert hU hq r₁₂ r₃ s₂ h₁₂ hK₃ hM₁₂ t₃ u₃ hqW hMW hM e e₁,
    ← LinearMap.congr_fun (A.relabel_relabel hqW I₁ I₂ hM c) (B.mul u₃ e₁ (B.mul s₂ e x y) z),
    LinearMap.comp_apply]
  refine Eq.trans ?_ ((B.levelMul_radius hU' hq' r₁ r₂₃ hL hL h₂₃ hM₂₃ u₂ t₂ hqW I₂ hMW' hM e₂ x
    (B.mul s₃ e' y z)).symm.trans (by rw [show A.relabel r₁ hL hL a x = x from
      LinearMap.congr_fun (A.pathMap_const r₁ hL a) x]; rfl))
  rw [levelMul_apply]
  congr 1
  exact (LinearMap.congr_fun (A.pathMap_eq hqW.isTransversal_const I₁ I₂ hC c) _).trans
    (B.mul_assoc' s₂ s₃ u₃ u₂ hsub C hprod e e' e₁ e₂ x y z)

/-- The products with the class of an empty inner link fill the homology. -/
theorem surjective_mul_one {K : SpaceLink} (hK : K.1 = 0) (hs : IsBallSplit L K o ρ)
    (e : a + 0 = a) : Function.Surjective fun x : A.space L a => B.mul hs e x (B.one K hK) := by
  let g : A.space L a →ₗ[k] A.space (L.insert K hs) a := (B.mul hs e).flip (B.one K hK)
  have hcomp : ∀ (u h : ℤ) (e' : u + h = a) (x : A.space L u) (y : A.space K h),
      B.mul hs e' x y ∈ LinearMap.range g := fun u h e' x y => by
    by_cases hh : h = 0
    · subst hh
      obtain rfl : u = a := by linarith
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 <| show y ∈ Submodule.span k {B.one K hK} by
        rw [(B.one_spans' K hK).2.2.1]; trivial
      exact ⟨r • x, by simp [g]⟩
    · rw [@Subsingleton.elim _ ((B.one_spans' K hK).2.2.2 h hh) y 0, map_zero]
      exact zero_mem _
  intro z
  obtain ⟨t, rfl⟩ := (B.mul_bijective' hs a).2 z
  refine LinearMap.mem_range.1 (show _ ∈ LinearMap.range g from ?_)
  induction t using DirectSum.induction_on with
  | zero => simp
  | of u t =>
    rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact hcomp u _ _ x y
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- **A product with an empty inner link is a change of parametrisation.** -/
theorem levelMul_one_right {K : SpaceLink} (hK : K.1 = 0) (hs : IsBallSplit L K o ρ)
    (hq : W.IsRegular q) (hLK : W.IsLevelLink q (L.insert K hs)) (hL : W.IsLevelLink q L)
    (hM : W.IsLevelLink q M) (e : a + 0 = a) (x : A.space L a) :
    B.levelMul hs hq hLK hM e x (B.one K hK) = A.relabel hq hL hM a x := by
  set g : A.space L a → A.space L a := fun x => B.levelMul hs hq hLK hL e x (B.one K hK)
  have hsurj : Function.Surjective g := fun z => by
    obtain ⟨x, hx⟩ := B.surjective_mul_one hK hs e (A.relabel hq hL hLK a z)
    refine ⟨x, (congrArg _ hx).trans ?_⟩
    exact (LinearMap.congr_fun (A.relabel_relabel hq hL hLK hL a) z).trans
      (LinearMap.congr_fun (A.pathMap_const hq hL a) z)
  -- the product is idempotent
  have hidem : ∀ x, g (g x) = g x := fun x => by
    have hempty : K.2.carrier = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨i, -⟩ := Set.mem_iUnion.1 hy
      exact (hK ▸ i : Fin 0).elim0
    have hvK : (LevelFamily.vacant W).IsLevelLink q K := ⟨hempty, fun _ _ h => h.elim⟩
    have hagree : W.AgreeOn W W.dom :=
      ⟨W.isOpen_dom', ⟨subset_rfl, subset_rfl⟩, fun _ _ _ => Iff.rfl,
        fun U g U' g' hg hg' p hp _ => W.compatible' U g U' g' hg hg' p hp⟩
    have hU : IsUnion W W (LevelFamily.vacant W) W.dom := hagree.isUnion
    have hρ := half_pos hs.2.2
    have s₃ : IsBallSplit K K o (ρ / 2) := ⟨hempty ▸ empty_subset _, by simp [hempty], hρ⟩
    have t₃ : IsBallSplit L K o (ρ / 2) := ⟨hempty ▸ empty_subset _,
      hs.2.1.mono_right (Metric.closedBall_subset_closedBall (half_le_self hs.2.2.le)), hρ⟩
    have hv := LevelFamily.isRegular_vacant (W := W) hq.1
    have hKK : (LevelFamily.vacant W).IsLevelLink q (K.insert K s₃) := by
      refine ⟨Set.eq_empty_of_forall_notMem fun y hy => ?_, fun _ _ h => h.elim⟩
      obtain ⟨i, -⟩ := Set.mem_iUnion.1 hy
      exact (show K.1 + K.1 = 0 by omega ▸ i : Fin 0).elim0
    have hLK' := isLevelLink_insert hU hq.1 hq hv hL hvK t₃
    have hone : B.levelMul s₃ hv hKK hvK (add_zero (0 : ℤ)) (B.one K hK) (B.one K hK) =
        B.one K hK :=
      (B.levelMul_one hK s₃ hv hKK hvK hvK _ (B.one K hK)).trans
        (LinearMap.congr_fun (A.pathMap_const hv hvK 0) _)
    have h := B.levelMul_assoc hU hU hq.1 hq.1 hq hv hq hv hq hL hvK hs s₃ hLK hKK hL hvK t₃ hs
      (Metric.closedBall_subset_ball (half_lt_self hs.2.2)) hLK' hLK hL e (add_zero (0 : ℤ)) e e x
      (B.one K hK) (B.one K hK)
    rw [hone] at h
    refine Eq.trans ?_ h
    have hr := B.levelMul_radius hU hq.1 hq hv hL hL hvK hvK hs t₃ hq hLK hLK' hL e
      (g x) (B.one K hK)
    rw [show A.relabel hq hL hL a (g x) = g x from
        LinearMap.congr_fun (A.pathMap_const hq hL a) _,
      show A.relabel hv hvK hvK 0 (B.one K hK) = B.one K hK from
        LinearMap.congr_fun (A.pathMap_const hv hvK 0) _] at hr
    exact hr.symm
  obtain ⟨z, rfl⟩ := hsurj x
  exact ((B.relabel_levelMul hs hq hLK hL hM e (g z) (B.one K hK)).symm).trans
    (congrArg _ (hidem z))

end Lasagna.GlTwo.BallProduct

end
