/-
Transports on a product of two spaces with a group which acts on both factors.
-/
import Canon.Lemmas.Covering.Transport
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Quotient

/-!
# Transports on a product

Let a group act on two connected spaces `S` and `P` and on the unit quaternions by conjugation with
quaternions `q g`, two of which anticommute.  A transport on the product which both actions carry
to its conjugates is trivial up to sign: the holonomies along `S` and those along `P` commute or
anticommute as the quaternions do, which leaves only one possibility.

## Main definition

* `FurtherProofs.PropertyP.rotation u`: the conjugation of quaternions with the unit `u`.

## Main result

* `FurtherProofs.PropertyP.IsTwistedTransport.exists_rotation_eq`: the transport is trivial up to
  sign.
-/

open scoped Quaternion
open Set

universe u

noncomputable section

namespace FurtherProofs.PropertyP

/-- The conjugation of quaternions with a unit. -/
def rotation : unitary ℍ[ℝ] →* ℍ[ℝ] →L[ℝ] ℍ[ℝ] where
  toFun u := ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] u (star (u : ℍ[ℝ]))
  map_one' := by ext1 v; simp
  map_mul' u v := by ext1 w; simp [mul_assoc]

theorem rotation_apply (u : unitary ℍ[ℝ]) (v : ℍ[ℝ]) : rotation u v = u * v * star (u : ℍ[ℝ]) :=
  rfl

@[simp]
theorem rotation_neg (u : unitary ℍ[ℝ]) : rotation (-u) = rotation u := by
  ext1 v
  simp [rotation_apply, Unitary.coe_neg]

/-- Two commuting square roots of minus one are equal up to sign. -/
theorem eq_or_eq_neg_of_mul_self {a b : ℍ[ℝ]} (h : a * b = b * a) (ha : a * a = -1)
    (hb : b * b = -1) : a = b ∨ a = -b := by
  have h1 : (a - b) * (a + b) = 0 := by
    rw [sub_mul, mul_add, mul_add, ha, hb, h]
    abel
  exact (mul_eq_zero.1 h1).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

/-- Units which commute up to the same central elements with two pairs of anticommuting units that
are conjugate by `c` are conjugate by `c` up to sign. -/
theorem rotation_mul_eq {e d : Fin 2 → unitary ℍ[ℝ]} (he : IsUnitPair fun k => (e k : ℍ[ℝ]))
    {c u v : unitary ℍ[ℝ]} (hc : ∀ k, e k * c = c * d k)
    (h : ∀ k, ∃ z : unitary ℍ[ℝ], (∀ y, z * y = y * z) ∧ u * d k = z * (d k * u) ∧
      v * e k = z * (e k * v)) : rotation (c * u) = rotation (v * c) := by
  set x : unitary ℍ[ℝ] := v⁻¹ * (c * u * c⁻¹) with hx
  have h1 : ∀ k, x * e k = e k * x := fun k => by
    obtain ⟨z, hz, hu, hv⟩ := h k
    have h2 : c⁻¹ * e k = d k * c⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hc, mul_inv_cancel_right]
    have h3 : e k * v⁻¹ = v⁻¹ * (z * e k) := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hv, ← mul_assoc, mul_inv_cancel_right]
    calc x * e k = v⁻¹ * (c * (u * d k) * c⁻¹) := by simp only [hx, mul_assoc, h2]
      _ = v⁻¹ * (z * (c * d k)) * (u * c⁻¹) := by
        rw [hu, ← mul_assoc c z, ← hz]
        simp only [mul_assoc]
      _ = e k * x := by
        rw [← hc, ← mul_assoc z, ← mul_assoc v⁻¹ (z * e k) c, ← h3]
        simp only [hx, mul_assoc]
  have hcu : c * u = v * x * c := by simp [hx, mul_assoc]
  rcases he.eq_one_or_of_commute (CStarRing.norm_coe_unitary x) fun k => congrArg Subtype.val (h1 k)
    with h2 | h2
  · rw [hcu, show x = 1 from Subtype.ext h2, mul_one]
  · rw [hcu, show x = -1 from Subtype.ext h2, mul_neg, mul_one, neg_mul, rotation_neg]

variable {S P : Type*} [TopologicalSpace S] [TopologicalSpace P] {G : Type*} [CommGroup G]
  [MulAction G S] [MulAction G P] {τ : PathTransport (S × P) (unitary ℍ[ℝ])}
  {q : G → unitary ℍ[ℝ]}

variable (τ q) in
/-- The actions of the group on the two factors carry the transport to its conjugates. -/
def IsTwistedTransport : Prop :=
  ∀ (g h : G) {x y x' y' : S × P} (γ : Path x y) (γ' : Path x' y'),
    (∀ t, γ' t = (g • (γ t).1, h • (γ t).2)) →
      τ.toFun γ' = q (g * h) * τ.toFun γ * (q (g * h))⁻¹

/-- The holonomies along the two factors commute as the quaternions do. -/
theorem IsTwistedTransport.mul_eq (hτ : IsTwistedTransport τ q) {g h : G} {s : S} {p : P}
    (γ : Path s (g • s)) (δ : Path p (h • p)) :
    τ.toFun (γ.prod (.refl p)) * q g * (τ.toFun ((Path.refl s).prod δ) * q h) =
        τ.toFun (γ.prod δ) * (q g * q h) ∧
      τ.toFun ((Path.refl s).prod δ) * q h * (τ.toFun (γ.prod (.refl p)) * q g) =
        τ.toFun (γ.prod δ) * (q h * q g) := by
  have h1 := hτ g 1 ((Path.refl s).prod δ) ((Path.refl (g • s)).prod δ) fun t => by simp
  have h2 := hτ 1 h (γ.prod (.refl p)) (γ.prod (.refl (h • p))) fun t => by simp
  rw [mul_one] at h1
  rw [one_mul] at h2
  have h3 : τ.toFun (γ.prod δ) =
      τ.toFun (γ.prod (.refl p)) * τ.toFun ((Path.refl (g • s)).prod δ) := by
    rw [← τ.map_trans, Path.trans_prod_eq_prod_trans]
    exact τ.map_homotopic ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl γ).symm
      (Path.Homotopy.reflTrans δ).symm⟩
  have h4 : τ.toFun (γ.prod δ) =
      τ.toFun ((Path.refl s).prod δ) * τ.toFun (γ.prod (.refl (h • p))) := by
    rw [← τ.map_trans, Path.trans_prod_eq_prod_trans]
    exact τ.map_homotopic ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans γ).symm
      (Path.Homotopy.transRefl δ).symm⟩
  constructor
  · rw [h3, h1]
    group
  · rw [h4, h2]
    group

/-- Anticommuting units are a pair. -/
theorem isUnitPair_coe {e : Fin 2 → unitary ℍ[ℝ]} (h : e 0 * e 1 = -(e 1 * e 0)) :
    IsUnitPair fun k => (e k : ℍ[ℝ]) :=
  isUnitPair_of_anticommute (fun k => CStarRing.norm_coe_unitary (e k))
    (congrArg Subtype.val h)

/-- **A twisted transport on a product is trivial up to sign**, if two quaternions of the group
anticommute. -/
theorem IsTwistedTransport.exists_rotation_eq [PathConnectedSpace S] [PathConnectedSpace P]
    [ContinuousConstSMul G S] [ContinuousConstSMul G P] (hτ : IsTwistedTransport τ q)
    (hq : ∀ g h, q (g * h) = q g * q h ∨ q (g * h) = -(q g * q h)) {a b : G}
    (hab : q a * q b = -(q b * q a)) :
    ∃ w : S × P → unitary ℍ[ℝ],
      (∀ {x y} (γ : Path x y), rotation (w y) = rotation (w x * τ.toFun γ)) ∧
        ∀ (g h : G) (x : S × P),
          rotation (w (g • x.1, h • x.2) * q (g * h)) = rotation (q (g * h) * w x) := by
  obtain ⟨s₀⟩ : Nonempty S := inferInstance
  obtain ⟨p₀⟩ : Nonempty P := inferInstance
  let A : ∀ {g : G}, Path s₀ (g • s₀) → unitary ℍ[ℝ] := fun {g} γ =>
    τ.toFun (γ.prod (.refl p₀)) * q g
  let B : ∀ {g : G}, Path p₀ (g • p₀) → unitary ℍ[ℝ] := fun {g} δ =>
    τ.toFun ((Path.refl s₀).prod δ) * q g
  have hAB : ∀ {g h : G} (γ : Path s₀ (g • s₀)) (δ : Path p₀ (h • p₀)),
      A γ * B δ = τ.toFun (γ.prod δ) * (q g * q h) ∧
        B δ * A γ = τ.toFun (γ.prod δ) * (q h * q g) := fun γ δ => hτ.mul_eq γ δ
  have hqr : ∀ g h, rotation (q (g * h)) = rotation (q g) * rotation (q h) := fun g h => by
    rcases hq g h with h1 | h1 <;> rw [h1] <;> simp
  have hq1 : rotation (q 1) = 1 := by
    rcases hq 1 1 with h1 | h1 <;> rw [mul_one] at h1
    · rw [left_eq_mul.1 h1, map_one]
    · have h2 : q 1 = -1 := by
        rw [← neg_mul, eq_comm, mul_eq_right] at h1
        rw [← h1, neg_neg]
      rw [h2, rotation_neg, map_one]
  have hcomm : ∀ g h, ∃ z : unitary ℍ[ℝ], (∀ y, z * y = y * z) ∧ q g * q h = z * (q h * q g) :=
    fun g h => by
      have h1 : q g * q h = q h * q g ∨ q g * q h = -(q h * q g) := by
        have h2 := hq h g
        rw [mul_comm] at h2
        rcases hq g h with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2
        exacts [Or.inl h2, Or.inr h2, Or.inr (neg_eq_iff_eq_neg.1 h2), Or.inl (neg_injective h2)]
      rcases h1 with h1 | h1
      · exact ⟨1, fun y => by simp, by rw [h1, one_mul]⟩
      · exact ⟨-1, fun y => by simp, by rw [h1, neg_one_mul]⟩
  -- the holonomies of the two elements
  let g : Fin 2 → G := ![a, b]
  let a' : Fin 2 → unitary ℍ[ℝ] := fun k => A (PathConnectedSpace.somePath s₀ (g k • s₀))
  let b' : Fin 2 → unitary ℍ[ℝ] := fun k => B (PathConnectedSpace.somePath p₀ (g k • p₀))
  have h01 : a' 0 * b' 1 = -(b' 1 * a' 0) := by
    rw [(hAB _ _).1, (hAB _ _).2, show q (g 0) * q (g 1) = -(q (g 1) * q (g 0)) from hab, mul_neg]
  have h10 : a' 1 * b' 0 = -(b' 0 * a' 1) := by
    rw [(hAB _ _).1, (hAB _ _).2,
      show q (g 0) * q (g 1) = -(q (g 1) * q (g 0)) from hab, mul_neg, neg_neg]
  have hη : ∀ k, ∃ η : unitary ℍ[ℝ], (∀ y, η * y = y * η) ∧ a' k = η * b' k := fun k => by
    have h1 : a' k * b' k = b' k * a' k := by rw [(hAB _ _).1, (hAB _ _).2]
    have h2 : (a' k : ℍ[ℝ]) * a' k = -1 ∧ (b' k : ℍ[ℝ]) * b' k = -1 := by
      have h3 := isUnitPair_coe (e := ![a' 0, b' 1]) h01
      have h4 := isUnitPair_coe (e := ![a' 1, b' 0]) h10
      fin_cases k
      exacts [⟨h3.mul_self 0, h4.mul_self 1⟩, ⟨h4.mul_self 0, h3.mul_self 1⟩]
    rcases eq_or_eq_neg_of_mul_self (congrArg Subtype.val h1) h2.1 h2.2 with h3 | h3
    · exact ⟨1, fun y => by simp, by rw [one_mul]; exact Subtype.ext h3⟩
    · exact ⟨-1, fun y => by simp, by rw [neg_one_mul]; exact Subtype.ext h3⟩
  have hb : b' 0 * b' 1 = -(b' 1 * b' 0) := by
    obtain ⟨η, h1, h2⟩ := hη 0
    rw [h2] at h01
    generalize b' 0 = x, b' 1 = y at h01 ⊢
    refine mul_left_cancel (a := η) ?_
    rw [← mul_assoc, h01, ← mul_assoc y, ← h1 y, mul_assoc, mul_neg]
  obtain ⟨c, hc1, hc⟩ := (isUnitPair_coe (e := fun k => q (g k)) hab).exists_conj_eq
    (isUnitPair_coe hb)
  let c₀ : unitary ℍ[ℝ] := ⟨c, mem_unitary_of_norm hc1⟩
  have hc₀ : ∀ k, q (g k) * c₀ = c₀ * b' k := fun k => Subtype.ext (hc k)
  have hcA : ∀ {h : G} (γ : Path s₀ (h • s₀)), rotation (c₀ * A γ) = rotation (q h * c₀) :=
    fun {h} γ => rotation_mul_eq (isUnitPair_coe (e := fun k => q (g k)) hab) hc₀ fun k => by
      obtain ⟨z, hz, hzq⟩ := hcomm h (g k)
      refine ⟨z, hz, ?_, hzq⟩
      rw [(hAB γ _).1, (hAB γ _).2, hzq, ← mul_assoc, ← hz, mul_assoc]
  have hcB : ∀ {h : G} (δ : Path p₀ (h • p₀)), rotation (c₀ * B δ) = rotation (q h * c₀) :=
    fun {h} δ => rotation_mul_eq (isUnitPair_coe (e := fun k => q (g k)) hab) hc₀ fun k => by
      obtain ⟨z, hz, hzq⟩ := hcomm h (g k)
      obtain ⟨η, h1, h2⟩ := hη k
      refine ⟨z, hz, ?_, hzq⟩
      have h3 : B δ * a' k = z * (a' k * B δ) := by
        rw [(hAB _ δ).1, (hAB _ δ).2, hzq, ← mul_assoc, ← hz, mul_assoc]
      rw [h2] at h3
      generalize B δ = x, b' k = y at h3 ⊢
      refine mul_left_cancel (a := η) ?_
      rw [← mul_assoc, h1 x, mul_assoc, h3, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        hz η]
  have hK : ∀ {g h : G} (ε : Path (s₀, p₀) (g • s₀, h • p₀)),
      rotation (c₀ * τ.toFun ε * q (g * h)) = rotation (q (g * h) * c₀) := fun {g h} ε => by
    have h1 : ε = (ε.map continuous_fst).prod (ε.map continuous_snd) := Path.ext rfl
    have h2 := (hAB (ε.map continuous_fst) (ε.map continuous_snd)).1
    have h3 : rotation (c₀ * τ.toFun ε * q (g * h)) =
        rotation (c₀ * (τ.toFun ε * (q g * q h))) := by
      simp only [map_mul, hqr, mul_assoc]
    rw [h3, h1]
    erw [← h2]
    rw [← mul_assoc, map_mul, hcA, map_mul, mul_assoc, ← map_mul, hcB, map_mul, map_mul, hqr,
      mul_assoc]
  have hind : ∀ {x : S × P} (δ δ' : Path (s₀, p₀) x),
      rotation (c₀ * τ.toFun δ) = rotation (c₀ * τ.toFun δ') := fun {x} δ δ' => by
    have h1 := hK (g := 1) (h := 1) ((δ.trans δ'.symm).cast rfl (by simp))
    have h2 : τ.toFun δ'.symm * τ.toFun δ' = 1 := by
      rw [← τ.map_trans, τ.map_homotopic ⟨(Path.Homotopy.reflSymmTrans δ').symm⟩, τ.map_refl]
    rw [mul_one, map_mul, hq1, mul_one, map_mul (f := rotation) (q 1), hq1, one_mul, τ.map_cast,
      τ.map_trans] at h1
    rw [map_mul (f := rotation) c₀ (τ.toFun δ'), ← h1, ← map_mul, mul_assoc, mul_assoc, h2, mul_one]
  let γ : ∀ x, Path (s₀, p₀) x := PathConnectedSpace.somePath (s₀, p₀)
  refine ⟨fun x => c₀ * τ.toFun (γ x), fun {x y} δ => ?_, fun g h x => ?_⟩
  · rw [hind (γ y) ((γ x).trans δ), τ.map_trans, mul_assoc]
  · have hf : Continuous fun y : S × P => (g • y.1, h • y.2) :=
      (continuous_fst.const_smul g).prodMk (continuous_snd.const_smul h)
    let δ : Path (s₀, p₀) (g • s₀, h • p₀) :=
      (PathConnectedSpace.somePath s₀ (g • s₀)).prod (PathConnectedSpace.somePath p₀ (h • p₀))
    have h1 := hτ g h (γ x) ((γ x).map hf) fun t => rfl
    have h2 : rotation (c₀ * τ.toFun (γ (g • x.1, h • x.2)) * q (g * h)) =
        rotation (c₀ * τ.toFun (δ.trans ((γ x).map hf)) * q (g * h)) := by
      rw [map_mul, map_mul (f := rotation) (c₀ * τ.toFun (δ.trans _)), hind]
    rw [h2, τ.map_trans, h1, ← mul_assoc (q (g * h)), map_mul (f := rotation) (q (g * h) * c₀),
      ← hK δ, ← map_mul]
    congr 1
    group

end FurtherProofs.PropertyP
