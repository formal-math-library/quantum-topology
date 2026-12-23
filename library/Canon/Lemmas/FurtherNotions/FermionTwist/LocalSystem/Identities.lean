import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Products
import Canon.Lemmas.FurtherNotions.FermionTwist.SignedMaps
import Canon.Lemmas.Supergeometry.SignRule

/-!
# Identities between maps of local systems

Every section of the sheaf of a local system is locally a sum of products of homogeneous functions
and homogeneous flat sections.  So identities between composites of maps and products hold for all
sections if they hold on the fibres.
-/

open TopologicalSpace

noncomputable section

universe u

namespace FurtherNotions.LocalSystem

open Supermanifold ModuleSheaf

variable {S T R : Supermanifold.{u}} {F F₁ F₂ F₃ F₄ F₁₂ F₂₃ : LocalSystem S} {U W : Opens S.space}

/-- A function is homogeneous of degree `p`. -/
def IsFunctionOfDegree (a : S.functions U) (p : ℕ) : Prop :=
  (S.functions U).parity a = (-1 : ℤ) ^ p • a

theorem IsFunctionOfDegree.mul {a b : S.functions U} {p q : ℕ} (ha : IsFunctionOfDegree a p)
    (hb : IsFunctionOfDegree b q) : IsFunctionOfDegree (a * b : S.functions U) (p + q) := by
  rw [IsFunctionOfDegree, map_mul, ha, hb, smul_mul_smul_comm, pow_add]

theorem IsFunctionOfDegree.smul {a : S.functions U} {p : ℕ} (ha : IsFunctionOfDegree a p) (n : ℤ) :
    IsFunctionOfDegree (n • a : S.functions U) p := by
  rw [IsFunctionOfDegree, map_zsmul, ha, smul_comm]

/-- An elementary section of degree `p` is the product of a homogeneous function and a homogeneous
flat section. -/
def IsElementary (x : F.sheaf.sections U) (p : ℕ) : Prop :=
  ∃ (a : S.functions U) (e : F.FlatSection U) (α ε : ℕ), IsFunctionOfDegree a α ∧
    e.flip = (-1 : ℤ) ^ ε • e ∧ α + ε = p ∧ x = a • F.flat e

theorem IsElementary.restrict {x : F.sheaf.sections U} {p : ℕ} (hx : IsElementary x p)
    (h : W ≤ U) : IsElementary (F.sheaf.restrict h x) p := by
  obtain ⟨a, e, α, ε, ha, he, hp, rfl⟩ := hx
  refine ⟨S.restrict h a, e.restrict h, α, ε, ?_,
    (congrArg (FlatSection.restrict h) he).trans (map_zsmul _ _ _), hp, ?_⟩
  · rw [IsFunctionOfDegree, ← (S.restrict h).map_parity, ha]
    exact map_zsmul (S.restrict h).toAlgHom _ _
  · rw [F.sheaf.restrict_smul, restrict_flat]

theorem isElementary_zero (p : ℕ) : IsElementary (0 : F.sheaf.sections U) p := by
  refine ⟨0, 0, p, 0, ?_, (map_zero _).trans (smul_zero _).symm, add_zero p, (zero_smul _ _).symm⟩
  rw [IsFunctionOfDegree, map_zero, smul_zero]

theorem IsElementary.hasDegree {x : F.sheaf.sections U} {p : ℕ} (hx : IsElementary x p) :
    F.sheaf.HasDegree x p := by
  obtain ⟨a, e, α, ε, ha, he, rfl, rfl⟩ := hx
  rw [HasDegree, F.sheaf.parity_smul, ha, parity_flat, he, map_zsmul, smul_assoc, smul_comm a,
    smul_smul, pow_add]

/-- A property of sections which is local and additive holds for all sections if it holds for the
elementary ones. -/
theorem sheaf_induction {P : ∀ U : Opens S.space, F.sheaf.sections U → Prop}
    (hloc : ∀ {U} x, (∀ s ∈ U, ∃ (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧
      P W (F.sheaf.restrict hW x)) → P U x)
    (hadd : ∀ {U x y}, P U x → P U y → P U (x + y))
    (hgen : ∀ {U x p}, IsElementary x p → P U x) (x : F.sheaf.sections U) : P U x := by
  refine hloc x fun s hs => ?_
  obtain ⟨W, hW, hs', n, a, e, p, he, hx⟩ := exists_expansion x hs
  refine ⟨W, hW, hs', hx ▸ ?_⟩
  refine Finset.sum_induction _ (P W) (fun _ _ => hadd) (hgen (isElementary_zero 0)) fun i _ => ?_
  have h₀ : IsFunctionOfDegree (evenPart (a i)) 0 :=
    (parity_evenPart (a i)).trans (by rw [pow_zero, one_smul])
  have h₁ : IsFunctionOfDegree (oddComponent (a i)) 1 :=
    (parity_oddComponent (a i)).trans (by rw [pow_one, neg_one_smul])
  rw [← evenPart_add_oddComponent (a i), add_smul]
  exact hadd (hgen ⟨_, _, _, _, h₀, he i, rfl, rfl⟩) (hgen ⟨_, _, _, _, h₁, he i, rfl, rfl⟩)

/-- Induction for two sections. -/
theorem sheaf_induction₂
    {P : ∀ U : Opens S.space, F₁.sheaf.sections U → F₂.sheaf.sections U → Prop}
    (hloc : ∀ {U} x y, (∀ s ∈ U, ∃ (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧
      P W (F₁.sheaf.restrict hW x) (F₂.sheaf.restrict hW y)) → P U x y)
    (hadd₁ : ∀ {U x x' y}, P U x y → P U x' y → P U (x + x') y)
    (hadd₂ : ∀ {U x y y'}, P U x y → P U x y' → P U x (y + y'))
    (hgen : ∀ {U x y p q}, IsElementary x p → IsElementary y q → P U x y)
    (x : F₁.sheaf.sections U) (y : F₂.sheaf.sections U) : P U x y := by
  refine sheaf_induction (P := fun U x => ∀ y, P U x y) (fun x hx y => hloc x y fun s hs => ?_)
    (fun hx hx' y => hadd₁ (hx y) (hx' y)) (fun {U x p} hx y => ?_) x y
  · obtain ⟨W, hW, hs', h⟩ := hx s hs
    exact ⟨W, hW, hs', h _⟩
  · refine sheaf_induction (P := fun U y => ∀ x, IsElementary x p → P U x y)
      (fun y hy x hx => hloc x y fun s hs => ?_) (fun hy hy' x hx => hadd₂ (hy x hx) (hy' x hx))
      (fun hy x hx => hgen hx hy) y x hx
    obtain ⟨W, hW, hs', h⟩ := hy s hs
    exact ⟨W, hW, hs', h _ (hx.restrict hW)⟩

/-- Induction for three sections. -/
theorem sheaf_induction₃ {P : ∀ U : Opens S.space, F₁.sheaf.sections U → F₂.sheaf.sections U →
      F₃.sheaf.sections U → Prop}
    (hloc : ∀ {U} x y z, (∀ s ∈ U, ∃ (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧ P W
      (F₁.sheaf.restrict hW x) (F₂.sheaf.restrict hW y) (F₃.sheaf.restrict hW z)) → P U x y z)
    (hadd₁ : ∀ {U x x' y z}, P U x y z → P U x' y z → P U (x + x') y z)
    (hadd₂ : ∀ {U x y y' z}, P U x y z → P U x y' z → P U x (y + y') z)
    (hadd₃ : ∀ {U x y z z'}, P U x y z → P U x y z' → P U x y (z + z'))
    (hgen : ∀ {U x y z p q r}, IsElementary x p → IsElementary y q → IsElementary z r → P U x y z)
    (x : F₁.sheaf.sections U) (y : F₂.sheaf.sections U) (z : F₃.sheaf.sections U) : P U x y z := by
  refine sheaf_induction (P := fun U x => ∀ y z, P U x y z)
    (fun x hx y z => hloc x y z fun s hs => ?_) (fun hx hx' y z => hadd₁ (hx y z) (hx' y z))
    (fun {U x p} hx y z => ?_) x y z
  · obtain ⟨W, hW, hs', h⟩ := hx s hs
    exact ⟨W, hW, hs', h _ _⟩
  · refine sheaf_induction₂ (P := fun U y z => ∀ x, IsElementary x p → P U x y z)
      (fun y z hy x hx => hloc x y z fun s hs => ?_)
      (fun hy hy' x hx => hadd₂ (hy x hx) (hy' x hx))
      (fun hy hy' x hx => hadd₃ (hy x hx) (hy' x hx)) (fun hy hz x hx => hgen hx hy hz) y z x hx
    obtain ⟨W, hW, hs', h⟩ := hy s hs
    exact ⟨W, hW, hs', h _ (hx.restrict hW)⟩

/-- Induction for four sections. -/
theorem sheaf_induction₄ {P : ∀ U : Opens S.space, F₁.sheaf.sections U → F₂.sheaf.sections U →
      F₃.sheaf.sections U → F₄.sheaf.sections U → Prop}
    (hloc : ∀ {U} x y z w, (∀ s ∈ U, ∃ (W : Opens S.space) (hW : W ≤ U), s ∈ W ∧ P W
      (F₁.sheaf.restrict hW x) (F₂.sheaf.restrict hW y) (F₃.sheaf.restrict hW z)
        (F₄.sheaf.restrict hW w)) → P U x y z w)
    (hadd₁ : ∀ {U x x' y z w}, P U x y z w → P U x' y z w → P U (x + x') y z w)
    (hadd₂ : ∀ {U x y y' z w}, P U x y z w → P U x y' z w → P U x (y + y') z w)
    (hadd₃ : ∀ {U x y z z' w}, P U x y z w → P U x y z' w → P U x y (z + z') w)
    (hadd₄ : ∀ {U x y z w w'}, P U x y z w → P U x y z w' → P U x y z (w + w'))
    (hgen : ∀ {U x y z w p q r t}, IsElementary x p → IsElementary y q → IsElementary z r →
      IsElementary w t → P U x y z w) (x : F₁.sheaf.sections U) (y : F₂.sheaf.sections U)
    (z : F₃.sheaf.sections U) (w : F₄.sheaf.sections U) : P U x y z w := by
  refine sheaf_induction (P := fun U x => ∀ y z w, P U x y z w)
    (fun x hx y z w => hloc x y z w fun s hs => ?_)
    (fun hx hx' y z w => hadd₁ (hx y z w) (hx' y z w)) (fun {U x p} hx y z w => ?_) x y z w
  · obtain ⟨W, hW, hs', h⟩ := hx s hs
    exact ⟨W, hW, hs', h _ _ _⟩
  · refine sheaf_induction₃ (P := fun U y z w => ∀ x, IsElementary x p → P U x y z w)
      (fun y z w hy x hx => hloc x y z w fun s hs => ?_)
      (fun hy hy' x hx => hadd₂ (hy x hx) (hy' x hx))
      (fun hy hy' x hx => hadd₃ (hy x hx) (hy' x hx))
      (fun hy hy' x hx => hadd₄ (hy x hx) (hy' x hx))
      (fun hy hz hw x hx => hgen hx hy hz hw) y z w x hx
    obtain ⟨W, hW, hs', h⟩ := hy s hs
    exact ⟨W, hW, hs', h _ (hx.restrict hW)⟩

theorem Mul.parity_app (m : Mul F₂ F₁ F) {s : S.space} {x : F₂.fibre s} {y : F₁.fibre s} {p q : ℕ}
    (hx : F₂.parity s x = (-1 : ℤ) ^ p • x) (hy : F₁.parity s y = (-1 : ℤ) ^ q • y) :
    F.parity s (m.app s x y) = (-1 : ℤ) ^ (p + q) • m.app s x y := by
  rw [m.app_parity, hx, hy, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, pow_add,
    mul_comm]

theorem Mul.flip_onFlat (m : Mul F₂ F₁ F) {e : F₂.FlatSection U} {e' : F₁.FlatSection U} {p q : ℕ}
    (he : e.flip = (-1 : ℤ) ^ p • e) (he' : e'.flip = (-1 : ℤ) ^ q • e') :
    (m.onFlat e e').flip = (-1 : ℤ) ^ (p + q) • m.onFlat e e' := by
  have h : (m.onFlat e e').flip = m.onFlat e.flip e'.flip :=
    Subtype.ext (funext fun s => m.app_parity s _ _)
  rw [h, he, he', map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, pow_add, mul_comm]

/-- The product of multiples of flat sections. -/
theorem Mul.bilinear_smul_smul (m : Mul F₂ F₁ F) {a b : S.functions U} {β ε : ℕ}
    (hb : IsFunctionOfDegree b β) {e : F₂.FlatSection U} (he : e.flip = (-1 : ℤ) ^ ε • e)
    (e' : F₁.FlatSection U) : m.bilinear.app U (a • F₂.flat e) (b • F₁.flat e') =
      ((-1 : ℤ) ^ (β * ε) • (a * b) : S.functions U) • F.flat (m.onFlat e e') := by
  rw [m.bilinear.app_smul_left, m.bilinear.app_smul_right, parity_flat, he, map_zsmul, map_zsmul,
    LinearMap.smul_apply, m.bilinear_flat]
  have h := evenPart_add_oddComponent b
  rcases β.even_or_odd with hβ | hβ
  · rw [IsFunctionOfDegree, hβ.neg_one_pow, one_smul] at hb
    have h₁ : oddComponent b = 0 := by rw [oddComponent, hb, sub_self, smul_zero]
    rw [h₁, add_zero] at h
    rw [h₁, h, zero_smul, add_zero, (hβ.mul_right ε).neg_one_pow, one_smul, mul_smul]
  · rw [IsFunctionOfDegree, hβ.neg_one_pow, neg_one_smul] at hb
    have h₁ : evenPart b = 0 := by rw [evenPart, hb, add_neg_cancel, smul_zero]
    rw [h₁, zero_add] at h
    rw [h₁, h, zero_smul, zero_add, pow_mul, hβ.neg_one_pow, smul_comm b ((-1 : ℤ) ^ ε),
      smul_comm a ((-1 : ℤ) ^ ε), smul_assoc, mul_smul]

/-- Products of three sections are associative if they are so on the fibres. -/
theorem Mul.bilinear_assoc {m₁₂ : Mul F₁ F₂ F₁₂} {m : Mul F₁₂ F₃ F} {m₂₃ : Mul F₂ F₃ F₂₃}
    {m' : Mul F₁ F₂₃ F} (h : ∀ s x y z, m.app s (m₁₂.app s x y) z = m'.app s x (m₂₃.app s y z))
    (x : F₁.sheaf.sections U) (y : F₂.sheaf.sections U) (z : F₃.sheaf.sections U) :
    m.bilinear.app U (m₁₂.bilinear.app U x y) z =
      m'.bilinear.app U x (m₂₃.bilinear.app U y z) := by
  refine sheaf_induction₃ (P := fun U x y z => m.bilinear.app U (m₁₂.bilinear.app U x y) z =
    m'.bilinear.app U x (m₂₃.bilinear.app U y z)) (fun x y z hx => F.sheaf.ext_near fun s hs => ?_)
    (fun hx hx' => by simp only [map_add, LinearMap.add_apply, hx, hx'])
    (fun hx hx' => by simp only [map_add, LinearMap.add_apply, hx, hx'])
    (fun hx hx' => by simp only [map_add, hx, hx']) (fun hx hy hz => ?_) x y z
  · obtain ⟨W, hW, hs', h⟩ := hx s hs
    refine ⟨W, hW, hs', ?_⟩
    simp only [← Bilinear.natural, h]
  obtain ⟨a, e, α, ε, ha, he, rfl, rfl⟩ := hx
  obtain ⟨b, f, β, φ, hb, hf, rfl, rfl⟩ := hy
  obtain ⟨c, g, γ, χ, hc, hg, rfl, rfl⟩ := hz
  rw [m₁₂.bilinear_smul_smul hb he, m₂₃.bilinear_smul_smul hc hf,
    m.bilinear_smul_smul hc (m₁₂.flip_onFlat he hf), m'.bilinear_smul_smul ((hb.mul hc).smul _) he]
  have hfl : m.onFlat (m₁₂.onFlat e f) g = m'.onFlat e (m₂₃.onFlat f g) :=
    Subtype.ext (funext fun s => h s.1 _ _ _)
  rw [hfl]
  congr 1
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, ← pow_add, ← pow_add, mul_assoc]
  congr 2
  ring

/-- Exchanging the factors of a product changes it by a sign if it does so on the fibres. -/
theorem Mul.bilinear_comm {m : Mul F₁ F₂ F} {m' : Mul F₂ F₁ F} (h : ∀ s x y (p q : ℕ),
      F₁.parity s x = (-1 : ℤ) ^ p • x → F₂.parity s y = (-1 : ℤ) ^ q • y →
        m.app s x y = (-1 : ℤ) ^ (p * q) • m'.app s y x)
    {x : F₁.sheaf.sections U} {y : F₂.sheaf.sections U} {p q : ℕ} (hx : F₁.sheaf.HasDegree x p)
    (hy : F₂.sheaf.HasDegree y q) :
    m.bilinear.app U x y = (-1 : ℤ) ^ (p * q) • m'.bilinear.app U y x := by
  refine Eq.trans ?_ (signed_apply hx hy (m'.bilinear.app U).flip)
  refine sheaf_induction₂ (P := fun U x y => m.bilinear.app U x y =
    signed (F₁.sheaf.parity U) (F₂.sheaf.parity U) (m'.bilinear.app U).flip x y)
    (fun x y hx => F.sheaf.ext_near fun s hs => ?_)
    (fun hx hx' => by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx'])
    (fun hx hx' => by rw [map_add, map_add, hx, hx']) (fun hx hy => ?_) x y
  · obtain ⟨W, hW, hs', h⟩ := hx s hs
    refine ⟨W, hW, hs', ?_⟩
    rw [← Bilinear.natural, h]
    simp only [signed_eq, LinearMap.flip_apply, ← ModuleSheaf.restrict_parity, ← map_add, ← map_sub,
      ← map_smul, Bilinear.natural]
  rw [signed_apply hx.hasDegree hy.hasDegree, LinearMap.flip_apply]
  obtain ⟨a, e, α, ε, ha, he, rfl, rfl⟩ := hx
  obtain ⟨b, f, β, φ, hb, hf, rfl, rfl⟩ := hy
  have hfl : m.onFlat e f = (-1 : ℤ) ^ (ε * φ) • m'.onFlat f e :=
    Subtype.ext (funext fun s => h s.1 _ _ _ _ (congrFun (congrArg Subtype.val he) s)
      (congrFun (congrArg Subtype.val hf) s))
  rw [m.bilinear_smul_smul hb he, m'.bilinear_smul_smul ha hf, hfl,
    (S.functions _).mul_comm_of_parity ha hb, map_zsmul, smul_assoc, smul_assoc, smul_assoc,
    smul_comm (b * a : S.functions _), smul_smul, smul_smul, smul_smul, ← pow_add, ← pow_add,
    ← pow_add, show (α + ε) * (β + φ) + α * φ = β * ε + α * β + ε * φ + 2 * (α * φ) by ring,
    pow_add _ _ (2 * _), pow_mul, neg_one_sq, one_pow, mul_one]

section Exchange

variable {G G₁ G₂ H H₁ H₂ : LocalSystem S} {u₂ : Mul F₂ G₂ H₂} {u₁ : Mul F₁ G₁ H₁} {k : Mul H₂ H₁ H}
  {g : Mul F₂ F₁ F} {g' : Mul G₂ G₁ G} {u : Mul F G H}

/-- Two products of four sections are exchanged up to a sign if they are so on the fibres. -/
theorem Mul.bilinear_exchange (h : ∀ s x₂ y₂ x₁ y₁ (p q : ℕ),
      F₁.parity s x₁ = (-1 : ℤ) ^ p • x₁ → G₂.parity s y₂ = (-1 : ℤ) ^ q • y₂ →
        k.app s (u₂.app s x₂ y₂) (u₁.app s x₁ y₁) =
          (-1 : ℤ) ^ (p * q) • u.app s (g.app s x₂ x₁) (g'.app s y₂ y₁))
    (x₂ : F₂.sheaf.sections U) {y₂ : G₂.sheaf.sections U} {x₁ : F₁.sheaf.sections U}
    (y₁ : G₁.sheaf.sections U) {p q : ℕ} (hx : F₁.sheaf.HasDegree x₁ p)
    (hy : G₂.sheaf.HasDegree y₂ q) :
    k.bilinear.app U (u₂.bilinear.app U x₂ y₂) (u₁.bilinear.app U x₁ y₁) =
      (-1 : ℤ) ^ (p * q) • u.bilinear.app U (g.bilinear.app U x₂ x₁) (g'.bilinear.app U y₂ y₁) := by
  refine Eq.trans ?_ (signed_apply hx hy ((u.bilinear.app U).compl₁₂ (g.bilinear.app U x₂)
    ((g'.bilinear.app U).flip y₁)))
  refine sheaf_induction₄ (P := fun U x₂ y₂ x₁ y₁ =>
    k.bilinear.app U (u₂.bilinear.app U x₂ y₂) (u₁.bilinear.app U x₁ y₁) =
      signed (F₁.sheaf.parity U) (G₂.sheaf.parity U) ((u.bilinear.app U).compl₁₂
        (g.bilinear.app U x₂) ((g'.bilinear.app U).flip y₁)) x₁ y₂)
    (fun x₂ y₂ x₁ y₁ hx => H.sheaf.ext_near fun s hs => ?_)
    (fun hx hx' => ?_) (fun hx hx' => ?_) (fun hx hx' => ?_) (fun hx hx' => ?_)
    (fun h₂ h₂' h₁ h₁' => ?_) x₂ y₂ x₁ y₁
  · obtain ⟨W, hW, hs', h⟩ := hx s hs
    refine ⟨W, hW, hs', ?_⟩
    rw [← Bilinear.natural, ← Bilinear.natural, ← Bilinear.natural, h]
    simp only [signed_eq, LinearMap.flip_apply, LinearMap.compl₁₂_apply,
      ← ModuleSheaf.restrict_parity, ← map_add, ← map_sub, ← map_smul, Bilinear.natural]
  · simp only [map_add, LinearMap.add_apply, hx, hx', signed_eq, LinearMap.compl₁₂_apply]
    abel
  · simp only [map_add, LinearMap.add_apply, hx, hx']
  · simp only [map_add, LinearMap.add_apply, hx, hx']
  · simp only [map_add, LinearMap.add_apply, hx, hx', signed_eq, LinearMap.compl₁₂_apply]
    abel
  rw [signed_apply h₁.hasDegree h₂'.hasDegree, LinearMap.compl₁₂_apply, LinearMap.flip_apply]
  obtain ⟨a₂, e₂, α₂, ε₂, ha₂, he₂, rfl, rfl⟩ := h₂
  obtain ⟨b₂, f₂, β₂, φ₂, hb₂, hf₂, rfl, rfl⟩ := h₂'
  obtain ⟨a₁, e₁, α₁, ε₁, ha₁, he₁, rfl, rfl⟩ := h₁
  obtain ⟨b₁, f₁, β₁, φ₁, hb₁, hf₁, rfl, rfl⟩ := h₁'
  have hfl : k.onFlat (u₂.onFlat e₂ f₂) (u₁.onFlat e₁ f₁) =
      (-1 : ℤ) ^ (ε₁ * φ₂) • u.onFlat (g.onFlat e₂ e₁) (g'.onFlat f₂ f₁) :=
    Subtype.ext (funext fun s => h s.1 _ _ _ _ _ _ (congrFun (congrArg Subtype.val he₁) s)
      (congrFun (congrArg Subtype.val hf₂) s))
  rw [u₂.bilinear_smul_smul hb₂ he₂, u₁.bilinear_smul_smul hb₁ he₁,
    k.bilinear_smul_smul ((ha₁.mul hb₁).smul _) (u₂.flip_onFlat he₂ hf₂), hfl,
    g.bilinear_smul_smul ha₁ he₂, g'.bilinear_smul_smul hb₁ hf₂,
    u.bilinear_smul_smul ((hb₂.mul hb₁).smul _) (g.flip_onFlat he₂ he₁), smul_mul_smul_comm,
    smul_mul_smul_comm, (S.functions _).mul_mul_mul_comm_of_parity ha₁ hb₂, map_zsmul]
  simp only [smul_assoc]
  rw [smul_comm (a₂ * a₁ * (b₂ * b₁) : S.functions _)]
  simp only [smul_smul, ← pow_add]
  rw [show (α₁ + ε₁) * (β₂ + φ₂) + ((β₂ + β₁) * (ε₂ + ε₁) + (α₁ * ε₂ + β₁ * φ₂)) =
    (α₁ + β₁) * (ε₂ + φ₂) + (β₂ * ε₂ + β₁ * ε₁ + (α₁ * β₂ + ε₁ * φ₂)) + 2 * (ε₁ * β₂) by ring,
    pow_add _ _ (2 * _), pow_mul, neg_one_sq, one_pow, mul_one]

end Exchange

section Pullback

variable {f : Supermanifold.Hom T S} {g : Supermanifold.Hom R T} {G G₁ G₂ : LocalSystem T}
  {H : LocalSystem R}

theorem Map.pullback_smul_flat (φ : Map f F G) (a : S.functions U) (e : F.FlatSection U) :
    φ.pullback.app U (a • F.flat e) = f.pullback U a • G.flat (φ.onFlat le_rfl e) := by
  rw [φ.pullback.app_smul, φ.pullback_flat]

theorem Map.flip_onFlat (φ : Map f F G) {e : F.FlatSection U} {p : ℕ}
    (he : e.flip = (-1 : ℤ) ^ p • e) : FlatSection.flip (φ.onFlat (le_refl (Opens.comap _ U)) e) =
      (-1 : ℤ) ^ p • φ.onFlat le_rfl e := by
  rw [← map_zsmul, ← he]
  exact Subtype.ext (funext fun t => (φ.app_parity t _).symm)

/-- The pullback of functions with values in local systems is functorial if it is so on the
fibres. -/
theorem Map.pullback_pullback {φ : Map f F G} {ψ : Map g G H} {χ : Map (f.comp g) F H}
    (h : ∀ r x, χ.app r x = ψ.app r (φ.app (g r) x)) (x : F.sheaf.sections U) :
    χ.pullback.app U x = ψ.pullback.app _ (φ.pullback.app U x) := by
  refine sheaf_induction (P := fun U x => χ.pullback.app U x =
    ψ.pullback.app _ (φ.pullback.app U x)) (fun x hx => H.sheaf.ext_near fun r hr => ?_)
    (fun hx hx' => ?_) (fun hx => ?_) x
  · obtain ⟨W, hW, hs', h⟩ := hx _ hr
    refine ⟨Opens.comap (f.comp g).toContinuousMap W, OrderHomClass.mono _ hW, hs',
      (χ.pullback.natural hW x).symm.trans (h.trans ?_)⟩
    rw [φ.pullback.natural hW]
    exact ψ.pullback.natural _ _
  · refine (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hx').trans ?_)
    rw [map_add]
    exact (map_add (ψ.pullback.app _) _ _).symm
  · obtain ⟨a, e, α, ε, ha, he, rfl, rfl⟩ := hx
    rw [χ.pullback_smul_flat, φ.pullback_smul_flat, ψ.pullback_smul_flat]
    exact congrArg (_ • H.flat ·) (Subtype.ext (funext fun r => h r.1 _))

/-- Pullbacks of products are products of pullbacks if this holds on the fibres. -/
theorem Map.pullback_bilinear {φ : Map f F G} {φ₂ : Map f F₂ G₂} {φ₁ : Map f F₁ G₁}
    {m : Mul F₂ F₁ F} {m' : Mul G₂ G₁ G}
    (h : ∀ t x y, φ.app t (m.app (f t) x y) = m'.app t (φ₂.app t x) (φ₁.app t y))
    (x : F₂.sheaf.sections U) (y : F₁.sheaf.sections U) :
    φ.pullback.app U (m.bilinear.app U x y) =
      m'.bilinear.app _ (φ₂.pullback.app U x) (φ₁.pullback.app U y) := by
  refine sheaf_induction₂ (P := fun U x y => φ.pullback.app U (m.bilinear.app U x y) =
      m'.bilinear.app _ (φ₂.pullback.app U x) (φ₁.pullback.app U y))
    (fun x y hx => G.sheaf.ext_near fun r hr => ?_)
    (fun hx hx' => by simp only [map_add, LinearMap.add_apply, hx, hx'])
    (fun hx hx' => by simp only [map_add, hx, hx']) (fun hx hy => ?_) x y
  · obtain ⟨W, hW, hs', h⟩ := hx _ hr
    refine ⟨Opens.comap f.toContinuousMap W, OrderHomClass.mono _ hW, hs', ?_⟩
    rw [← φ.pullback.natural hW, ← m.bilinear.natural, h, φ₂.pullback.natural hW,
      φ₁.pullback.natural hW, m'.bilinear.natural]
  · obtain ⟨a, e, α, ε, ha, he, rfl, rfl⟩ := hx
    obtain ⟨b, e', β, ε', hb, he', rfl, rfl⟩ := hy
    have hb' : IsFunctionOfDegree (f.pullback _ b) β := by
      rw [IsFunctionOfDegree, ← (f.pullback _).map_parity, hb]
      exact map_zsmul (f.pullback _).toAlgHom _ _
    rw [m.bilinear_smul_smul hb he, φ₂.pullback_smul_flat, φ₁.pullback_smul_flat,
      m'.bilinear_smul_smul hb' (φ₂.flip_onFlat he), φ.pullback_smul_flat]
    refine congrArg₂ (· • G.flat ·) ?_ (Subtype.ext (funext fun t => h t.1 _ _))
    exact (map_zsmul (f.pullback _).toAlgHom _ _).trans
      (congrArg _ (map_mul (f.pullback _).toAlgHom _ _))

/-- The pullback along an identity is the identity if it is so on the fibres. -/
theorem Map.pullback_id {φ : Map (.id S) F F} (h : ∀ s x, φ.app s x = x)
    (x : F.sheaf.sections U) : φ.pullback.app U x = x := by
  refine sheaf_induction (P := fun U x => φ.pullback.app U x = x)
    (fun x hx => F.sheaf.ext_near fun s hs => ?_) (fun hx hx' => ?_) (fun hx => ?_) x
  · obtain ⟨W, hW, hs', h⟩ := hx _ hs
    exact ⟨W, hW, hs', (φ.pullback.natural hW x).symm.trans h⟩
  · exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hx')
  · obtain ⟨a, e, α, ε, ha, he, rfl, rfl⟩ := hx
    refine (φ.pullback_smul_flat a e).trans ?_
    exact congrArg (_ • F.flat ·) (Subtype.ext (funext fun r => h r.1 _))

/-- The pullback along the flip is the grading involution if it is so on the fibres. -/
theorem Map.pullback_parity {φ : Map (parityHom S) F F} (h : ∀ s x, φ.app s x = F.parity s x)
    (x : F.sheaf.sections U) : φ.pullback.app U x = F.sheaf.parity U x := by
  refine sheaf_induction (P := fun U x => φ.pullback.app U x = F.sheaf.parity U x)
    (fun x hx => F.sheaf.ext_near fun s hs => ?_) (fun hx hx' => ?_) (fun hx => ?_) x
  · obtain ⟨W, hW, hs', h⟩ := hx _ hs
    refine ⟨W, hW, hs', (φ.pullback.natural hW x).symm.trans (h.trans ?_)⟩
    exact (F.sheaf.restrict_parity hW x).symm
  · exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hx').trans (map_add _ _ _).symm)
  · obtain ⟨a, e, α, ε, ha, he, rfl, rfl⟩ := hx
    refine (φ.pullback_smul_flat a e).trans ?_
    rw [F.sheaf.parity_smul, parity_flat]
    exact congrArg (_ • F.flat ·) (Subtype.ext (funext fun r => h r.1 _))

end Pullback

section Unit

variable {A : LocalSystem S} {e : A.FlatSection ⊤}

theorem flip_restrict_eq (he : e.flip = e) : FlatSection.flip (e.restrict (le_top : U ≤ ⊤)) =
    (-1 : ℤ) ^ 0 • e.restrict (le_top : U ≤ ⊤) :=
  (congrArg (FlatSection.restrict le_top) he).trans (by rw [pow_zero, one_smul])

theorem Mul.one_bilinear_smul {m : Mul A F₁ F} (he : e.flip = e) {a : S.functions U} {α : ℕ}
    (ha : IsFunctionOfDegree a α) (e' : F₁.FlatSection U) :
    m.bilinear.app U (A.sheaf.restrict le_top (A.flat e)) (a • F₁.flat e') =
      a • F.flat (m.onFlat (e.restrict le_top) e') := by
  have h := m.bilinear_smul_smul (a := 1) ha (flip_restrict_eq he) e'
  rwa [one_smul, mul_zero, pow_zero, one_smul, one_mul, ← restrict_flat] at h

/-- An even flat section is a left unit if it is so on the fibres. -/
theorem Mul.one_bilinear {m : Mul A F F} (he : e.flip = e)
    (h : ∀ s x, m.app s (e.1 ⟨s, trivial⟩) x = x) (x : F.sheaf.sections U) :
    m.bilinear.app U (A.sheaf.restrict le_top (A.flat e)) x = x := by
  refine sheaf_induction (P := fun U x =>
    m.bilinear.app U (A.sheaf.restrict le_top (A.flat e)) x = x)
    (fun x hx => F.sheaf.ext_near fun s hs => ?_)
    (fun hx hx' => by rw [map_add, hx, hx']) (fun hx => ?_) x
  · obtain ⟨W, hW, hs', h⟩ := hx _ hs
    refine ⟨W, hW, hs', Eq.trans ?_ h⟩
    rw [← m.bilinear.natural, A.sheaf.restrict_restrict]
  · obtain ⟨a, e', α, ε, ha, he', rfl, rfl⟩ := hx
    rw [m.one_bilinear_smul he ha]
    exact congrArg (a • F.flat ·) (Subtype.ext (funext fun s => h s.1 _))

/-- An even flat section is a right unit if it is so on the fibres. -/
theorem Mul.bilinear_one {m : Mul F A F} (h : ∀ s x, m.app s x (e.1 ⟨s, trivial⟩) = x)
    (x : F.sheaf.sections U) : m.bilinear.app U x (A.sheaf.restrict le_top (A.flat e)) = x := by
  refine sheaf_induction (P := fun U x =>
    m.bilinear.app U x (A.sheaf.restrict le_top (A.flat e)) = x)
    (fun x hx => F.sheaf.ext_near fun s hs => ?_)
    (fun hx hx' => by rw [map_add, LinearMap.add_apply, hx, hx']) (fun hx => ?_) x
  · obtain ⟨W, hW, hs', h⟩ := hx _ hs
    refine ⟨W, hW, hs', Eq.trans ?_ h⟩
    rw [← m.bilinear.natural, A.sheaf.restrict_restrict]
  · obtain ⟨a, e', α, ε, ha, he', rfl, rfl⟩ := hx
    rw [m.bilinear.app_smul_left, restrict_flat, m.bilinear_flat]
    exact congrArg (a • F.flat ·) (Subtype.ext (funext fun s => h s.1 _))

/-- If a map takes the product of an even flat section and a vector back to the vector on every
fibre, then the same holds for all functions with values in the local system. -/
theorem Map.pullback_one_bilinear {φ : Map (.id S) F F₁} {m : Mul A F₁ F} (he : e.flip = e)
    (h : ∀ s x, φ.app s (m.app s (e.1 ⟨s, trivial⟩) x) = x) (x : F₁.sheaf.sections U) :
    φ.pullback.app U (m.bilinear.app U (A.sheaf.restrict le_top (A.flat e)) x) = x := by
  refine sheaf_induction (P := fun U x =>
    φ.pullback.app U (m.bilinear.app U (A.sheaf.restrict le_top (A.flat e)) x) = x)
    (fun x hx => F₁.sheaf.ext_near fun s hs => ?_) (fun hx hx' => ?_) (fun hx => ?_) x
  · obtain ⟨W, hW, hs', h⟩ := hx _ hs
    refine ⟨W, hW, hs', (φ.pullback.natural hW _).symm.trans (Eq.trans ?_ h)⟩
    rw [← m.bilinear.natural, A.sheaf.restrict_restrict]
  · rw [map_add]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hx')
  · obtain ⟨a, e', α, ε, ha, he', rfl, rfl⟩ := hx
    rw [m.one_bilinear_smul he ha]
    refine (φ.pullback_smul_flat a _).trans ?_
    exact congrArg (_ • F₁.flat ·) (Subtype.ext (funext fun r => h r.1 _))

end Unit

end FurtherNotions.LocalSystem

end
