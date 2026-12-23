/-
The push-offs of a surface of Euclidean 3-space to its two sides, on first homology.
-/
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertCut
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Knot.SeifertMatrix

/-!
# The two push-offs of a surface on first homology, and the linking map

Let `F` be a compact smooth surface in `ℝ³` with boundary curve `C` and a smooth field `ν` of unit
normal vectors, and let `U = Knot.cutOpen F C` be the complement of `F` in the complement of `C`.
Pushing `F` a little along `ν`, or against `ν`, carries `F` into `U`.  This file describes the two
homomorphisms that these push-offs induce on first homology (the abelianised fundamental groups)
and pairs them with the linking numbers of the curves of `F`.

* `FundamentalGroup.abelianizationMap f q`: the homomorphism induced by a continuous map `f` on
  abelianised fundamental groups, written additively, the base point being moved along a path
  `q`; `FundamentalGroup.eq_abelianizationMap_of_representsLoop`: it carries the class of a
  closed curve `c` to the class of every closed curve homotopic to `f ∘ c`.
* `Knot.toAdd_linkingHom_mul_of_representsLoop`: the linking homomorphism of a closed curve `K`,
  on an element of the fundamental group of the complement that represents a differentiable
  closed curve `c`, is the Gauss linking integral of `K` and `c` divided by `4π`.
* `Knot.exists_pushOff_homs`: for closed curves `a i` of `F` with linking numbers
  `S i j = lk (a i, a j⁺)`, there are homomorphisms `Ip`, `Im` from the first homology of `F` to
  that of `U` and a homomorphism `ℓ` from the first homology of `U` to `ℤ^r` such that
  `ℓ ∘ Ip` has the matrix `S` and `ℓ ∘ Im` the transposed matrix on the classes of the `a i`,
  and such that `Ip`, `Im` compute the classes of the push-offs, by any small positive amounts,
  of the closed curves of `F \ C`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

/-- Conjugate elements of a group have the same image in its abelianisation. -/
theorem Abelianization.of_eq_of_isConj {G : Type*} [Group G] {g g' : G} (h : IsConj g g') :
    Abelianization.of g = Abelianization.of g' := by
  obtain ⟨a, ha⟩ := isConj_iff.1 h
  rw [← ha, map_mul, map_mul, mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homomorphism induced by a continuous map `f` on abelianised fundamental groups, written
additively, the base point `f x₀` being moved to `y₀` along a path `q`. -/
def abelianizationMap (f : C(X, Y)) {x₀ : X} {y₀ : Y} (q : Path (f x₀) y₀) :
    Additive (Abelianization (FundamentalGroup X x₀)) →+
      Additive (Abelianization (FundamentalGroup Y y₀)) :=
  MonoidHom.toAdditive (Abelianization.map
    ((fundamentalGroupMulEquivOfPath q).toMonoidHom.comp (FundamentalGroup.map f x₀)))

/-- The induced homomorphism on the class of an element of the fundamental group. -/
theorem abelianizationMap_of (f : C(X, Y)) {x₀ : X} {y₀ : Y} (q : Path (f x₀) y₀)
    (g : FundamentalGroup X x₀) :
    abelianizationMap f q (Additive.ofMul (Abelianization.of g)) =
      Additive.ofMul (Abelianization.of
        (fundamentalGroupMulEquivOfPath q (FundamentalGroup.map f x₀ g))) :=
  rfl

/-- The homomorphism induced by `f` on abelianised fundamental groups carries the class of a
closed curve `c` to the class of every closed curve homotopic to `f ∘ c`. -/
theorem eq_abelianizationMap_of_representsLoop (f : C(X, Y)) {x₀ : X} {y₀ : Y}
    (q : Path (f x₀) y₀) {h : FundamentalGroup X x₀} {c : C(Circle, X)}
    (hc : RepresentsLoop h c) {g : FundamentalGroup Y y₀} {c' : C(Circle, Y)}
    (hg : RepresentsLoop g c') (hh : c'.Homotopic (f.comp c)) :
    Additive.ofMul (Abelianization.of g) =
      abelianizationMap f q (Additive.ofMul (Abelianization.of h)) := by
  rw [abelianizationMap_of]
  have h1 : RepresentsLoop (fundamentalGroupMulEquivOfPath q (FundamentalGroup.map f x₀ h))
      (f.comp c) := (representsLoop_mulEquivOfPath_iff q).2 (hc.map f)
  exact congrArg Additive.ofMul (Abelianization.of_eq_of_isConj ((hg.of_homotopic hh).isConj h1))

end FundamentalGroup

namespace Knot

/-- The value of the linking homomorphism of a closed curve `K` on an element of the fundamental
group of its complement that represents a continuously differentiable closed curve `c`, times
`4π`, is the Gauss linking integral of `K` and `c`. -/
theorem toAdd_linkingHom_mul_of_representsLoop {K : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi)) {b : ↥(Set.range K)ᶜ}
    {g : FundamentalGroup ↥(Set.range K)ᶜ b} {c : C(Circle, ↥(Set.range K)ᶜ)}
    (hg : FundamentalGroup.RepresentsLoop g c)
    (hc : ContDiff ℝ 1 fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :
    ((Multiplicative.toAdd (linkingHom hK hp b g) : ℤ) : ℝ) * (4 * Real.pi) =
      linkingIntegral K fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨q, hq⟩ := hg
  rw [← linkingHom_mulEquivOfPath hK hp q g, hq]
  exact toAdd_linkingHom_mul hK hp hc (fun u t h => (c (Circle.exp t)).2 ⟨u, h⟩)
    (FundamentalGroup.circleLoop c) (fun s => rfl)

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A continuous map to `ℝ³` whose values lie off the surface `F`, as a map to the complement of
`F` in the complement of a curve `C` of `F`. -/
def toCutOpen {X : Type*} [TopologicalSpace X] (hCF : C ⊆ F)
    (φ : C(X, EuclideanSpace ℝ (Fin 3))) (hφ : ∀ x, φ x ∉ F) : C(X, ↥(cutOpen F C)) :=
  ⟨fun x => ⟨⟨φ x, fun h => hφ x (hCF h)⟩, hφ x⟩, (φ.continuous.subtype_mk _).subtype_mk _⟩

/-- The map `Knot.toCutOpen` does not move the points. -/
@[simp] theorem coe_toCutOpen {X : Type*} [TopologicalSpace X] (hCF : C ⊆ F)
    (φ : C(X, EuclideanSpace ℝ (Fin 3))) (hφ : ∀ x, φ x ∉ F) (x : X) :
    ((toCutOpen hCF φ hφ x : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) = φ x :=
  rfl

/-- The inclusion of the complement of the surface `F` in the complement of a closed curve `K`
of `F`. -/
def cutOpenToCompl (C : Set (EuclideanSpace ℝ (Fin 3))) {K : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hK : ∀ t, K t ∈ F) : C(↥(cutOpen F C), ↥(Set.range K)ᶜ) :=
  ⟨fun x => ⟨((x : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)), fun ⟨t, ht⟩ => x.2 (ht ▸ hK t)⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- The inclusion `Knot.cutOpenToCompl` does not move the points. -/
@[simp] theorem coe_cutOpenToCompl (C : Set (EuclideanSpace ℝ (Fin 3)))
    {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ∀ t, K t ∈ F) (x : ↥(cutOpen F C)) :
    (cutOpenToCompl C hK x : EuclideanSpace ℝ (Fin 3)) = ((x : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) :=
  rfl

/-- **The push-off homomorphisms and the linking map.**  Let `F` be a compact smooth surface in
`ℝ³` with boundary curve `C` and a smooth field `ν` of unit normal vectors, such that the
complement `U` of `F` in the complement of `C` is path connected.  Let `a i` be smooth closed
curves of `F`, represented by elements `g i` of the fundamental group of `F`, and let `S i j` be
the linking number of `a i` with the push-off of `a j` by `ε` along `ν`, for all small `ε > 0`.

Then there are `ε₀ > 0`, homomorphisms `Ip`, `Im` from the abelianised fundamental group of `F`
to that of `U`, and a homomorphism `ℓ` from the abelianised fundamental group of `U` to `ℤ^r`,
such that `ℓ (Ip [g j]) i = S i j` and `ℓ (Im [g j]) i = S j i`, and such that the following
holds.  For all continuous maps `ip`, `im` from `F \ C` to `U` that move every point `b` to
`b + s ν(b)`, respectively to `b - s ν(b)`, with `0 < s ≤ ε₀` depending on `b`, and for every
closed curve `c` of `F \ C`: the classes in `U` of the curves `ip ∘ c` and `im ∘ c` are the
images under `Ip` and `Im` of the class of `c` in `F`.

Here `Ip` and `Im` are induced by the push-offs of `F` by `ε₀` along and against `ν`, and the
`i`-th coordinate of `ℓ` is the linking number with the curve `a i`. -/
theorem exists_pushOff_homs (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    (hU : IsPathConnected (cutOpen F C)) (x₀ : F) (u₀ : ↥(cutOpen F C)) {r : ℕ}
    (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (g : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) :
    ∃ ε₀ > 0, ∃ (Ip Im : Additive (Abelianization (FundamentalGroup F x₀)) →+
        Additive (Abelianization (FundamentalGroup ↥(cutOpen F C) u₀)))
      (ℓ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F C) u₀)) →+ (Fin r → ℤ)),
      (∀ i j, ℓ (Ip (Additive.ofMul (Abelianization.of (g j)))) i = S i j) ∧
      (∀ i j, ℓ (Im (Additive.ofMul (Abelianization.of (g j)))) i = S j i) ∧
      ∀ ip im : C(↥(F \ C), ↥(cutOpen F C)),
        (∀ b, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧ ((ip b : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
          (b : EuclideanSpace ℝ (Fin 3)) + s • ν b) →
        (∀ b, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧ ((im b : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
          (b : EuclideanSpace ℝ (Fin 3)) - s • ν b) →
        ∀ (c : C(Circle, ↥(F \ C))) (gp gm : FundamentalGroup ↥(cutOpen F C) u₀)
          (h : FundamentalGroup F x₀),
          FundamentalGroup.RepresentsLoop gp (ip.comp c) →
          FundamentalGroup.RepresentsLoop gm (im.comp c) →
          FundamentalGroup.RepresentsLoop h ((inclDiff F C).comp c) →
            Additive.ofMul (Abelianization.of gp) = Ip (Additive.ofMul (Abelianization.of h)) ∧
            Additive.ofMul (Abelianization.of gm) = Im (Additive.ofMul (Abelianization.of h)) := by
  have hCF : C ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp
  have hνc : Continuous ν := hν.continuous
  obtain ⟨ε₁, hε₁, hcol⟩ := exists_pos_forall_sub_smul_ne_add_smul hF hint hedge
    hνc.continuousOn hunit ho
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
  have hδ' : (0 : ℝ) < δ := hδ
  have hmin : 0 < min δ ε₁ := lt_min hδ' hε₁
  set ε₀ : ℝ := min δ ε₁ / 2 with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have hε₀δ : ε₀ < δ := by
    have := min_le_left δ ε₁
    linarith
  have hε₀ε₁ : ε₀ < ε₁ := by
    have := min_le_right δ ε₁
    linarith
  -- the push-offs by at most `ε₀` leave the surface
  have hoffp : ∀ s : ℝ, 0 < s → s ≤ ε₀ → ∀ p ∈ F, p + s • ν p ∉ F := by
    intro s hs hs' p hp hmem
    have := hcol s hs (lt_of_le_of_lt hs' hε₀ε₁) 0 ⟨le_rfl, zero_le_one⟩ (p + s • ν p) hmem p hp
    simp at this
  have hoffm : ∀ s : ℝ, 0 < s → s ≤ ε₀ → ∀ p ∈ F, p - s • ν p ∉ F := by
    intro s hs hs' p hp hmem
    have := hcol s hs (lt_of_le_of_lt hs' hε₀ε₁) 1 ⟨zero_le_one, le_rfl⟩ p hp (p - s • ν p) hmem
    simp at this
  -- the two push-offs of the surface, as maps to the complement
  let pp : C(↥F, ↥(cutOpen F C)) := toCutOpen hCF
    ⟨fun p : F => (p : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν p, by fun_prop⟩
    (fun p => hoffp ε₀ hε₀pos le_rfl p p.2)
  let pm : C(↥F, ↥(cutOpen F C)) := toCutOpen hCF
    ⟨fun p : F => (p : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν p, by fun_prop⟩
    (fun p => hoffm ε₀ hε₀pos le_rfl p p.2)
  have : PathConnectedSpace ↥(cutOpen F C) := isPathConnected_iff_pathConnectedSpace.1 hU
  let qp : Path (pp x₀) u₀ := PathConnectedSpace.somePath _ _
  let qm : Path (pm x₀) u₀ := PathConnectedSpace.somePath _ _
  -- the curves and their linking homomorphisms
  set K : Fin r → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) with hKdef
  have hK1 : ∀ i, ContDiff ℝ 1 (K i) := fun i => (hsm i).of_le (by simp)
  have hKp : ∀ i, Function.Periodic (K i) (2 * Real.pi) := fun i t => by
    simp only [hKdef, Circle.periodic_exp t]
  have hKF : ∀ i t, K i t ∈ F := fun i t => (a i (Circle.exp t)).2
  let lk : ∀ i, FundamentalGroup ↥(cutOpen F C) u₀ →* Multiplicative ℤ := fun i =>
    (linkingHom (hK1 i) (hKp i) (cutOpenToCompl C (hKF i) u₀)).comp
      (FundamentalGroup.map (cutOpenToCompl C (hKF i)) u₀)
  -- the value of the linking homomorphisms on a differentiable closed curve off the surface
  have key : ∀ (i : Fin r) (w : FundamentalGroup ↥(cutOpen F C) u₀)
      (c : C(Circle, ↥(cutOpen F C))), FundamentalGroup.RepresentsLoop w c →
      ContDiff ℝ 1 (fun t : ℝ => ((c (Circle.exp t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3))) →
      ((Multiplicative.toAdd (lk i w) : ℤ) : ℝ) * (4 * Real.pi) = linkingIntegral (K i)
        (fun t : ℝ => ((c (Circle.exp t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3))) := by
    intro i w c hw hc
    have hw' := hw.map (cutOpenToCompl C (hKF i))
    have h1 := toAdd_linkingHom_mul_of_representsLoop (hK1 i) (hKp i) hw' hc
    exact h1
  have hround : ∀ (m : ℤ) (L : ℝ), (m : ℝ) * (4 * Real.pi) = L →
      round (L / (4 * Real.pi)) = m := by
    intro m L h
    have h4 : (4 * Real.pi) ≠ 0 := by positivity
    rw [← h, mul_div_assoc, div_self h4, mul_one, round_intCast]
  have hsmp : ∀ j, ContDiff ℝ 1 (fun t : ℝ => K j t + ε₀ • ν (K j t)) := fun j =>
    ((hsm j).add ((hν.comp (hsm j)).const_smul ε₀)).of_le (by simp)
  have hsmm : ∀ j, ContDiff ℝ 1 (fun t : ℝ => K j t - ε₀ • ν (K j t)) := fun j =>
    ((hsm j).sub ((hν.comp (hsm j)).const_smul ε₀)).of_le (by simp)
  refine ⟨ε₀, hε₀pos, FundamentalGroup.abelianizationMap pp qp,
    FundamentalGroup.abelianizationMap pm qm,
    AddMonoidHom.pi fun i => MonoidHom.toAdditiveLeft (Abelianization.lift (lk i)), ?_, ?_, ?_⟩
  · intro i j
    have hval := key i _ (pp.comp (a j))
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff qp).2 ((hrep j).map pp)) (hsmp j)
    rw [hsub ⟨hε₀pos, hε₀δ⟩ i j]
    exact (hround _ _ hval).symm
  · intro i j
    have hval := key i _ (pm.comp (a j))
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff qm).2 ((hrep j).map pm)) (hsmm j)
    have hswap : linkingIntegral (K i) (fun t : ℝ => K j t - ε₀ • ν (K j t)) =
        linkingIntegral (K j) (fun t : ℝ => K i t + ε₀ • ν (K i t)) := by
      rw [linkingIntegral_add_smul_eq_sub_smul hν (hcol ε₀ hε₀pos hε₀ε₁) (hsm j) (hsm i) (hKp j)
        (hKp i) (hKF j) (hKF i)]
      exact linkingIntegral_symm (hK1 i) (hsmm j)
        fun s t h => hoffm ε₀ hε₀pos le_rfl _ (hKF j t) (h ▸ hKF i s)
    rw [hsub ⟨hε₀pos, hε₀δ⟩ j i]
    exact (hround _ _ (hval.trans hswap)).symm
  · intro ip im hip him c gp gm h hgp hgm hh
    -- the straight homotopies from `ip`, `im` to the push-offs by `ε₀`
    have hbd : ∀ (t : unitInterval) (s : ℝ), 0 < s → s ≤ ε₀ →
        0 < (1 - (t : ℝ)) * s + (t : ℝ) * ε₀ ∧ (1 - (t : ℝ)) * s + (t : ℝ) * ε₀ ≤ ε₀ := by
      intro t s hs hs'
      have h0 := t.2.1
      have h1 := t.2.2
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
        · nlinarith [mul_nonneg h0 hε₀pos.le]
        · nlinarith [mul_nonneg (sub_nonneg.2 h1) hs.le]
      · nlinarith [mul_le_mul_of_nonneg_left hs' (sub_nonneg.2 h1)]
    have hHp : ∀ x : unitInterval × ↥(F \ C),
        (1 - (x.1 : ℝ)) • ((ip x.2 : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (x.1 : ℝ) • ((x.2 : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν x.2) ∉ F := by
      rintro ⟨t, b⟩ hmem
      obtain ⟨s, hs, hs', he⟩ := hip b
      have e : (1 - (t : ℝ)) • ((ip b : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (t : ℝ) • ((b : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν b) =
          (b : EuclideanSpace ℝ (Fin 3)) + ((1 - (t : ℝ)) * s + (t : ℝ) * ε₀) • ν b := by
        rw [he]
        module
      rw [e] at hmem
      exact hoffp _ (hbd t s hs hs').1 (hbd t s hs hs').2 b b.2.1 hmem
    have hHm : ∀ x : unitInterval × ↥(F \ C),
        (1 - (x.1 : ℝ)) • ((im x.2 : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (x.1 : ℝ) • ((x.2 : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν x.2) ∉ F := by
      rintro ⟨t, b⟩ hmem
      obtain ⟨s, hs, hs', he⟩ := him b
      have e : (1 - (t : ℝ)) • ((im b : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (t : ℝ) • ((b : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν b) =
          (b : EuclideanSpace ℝ (Fin 3)) - ((1 - (t : ℝ)) * s + (t : ℝ) * ε₀) • ν b := by
        rw [he]
        module
      rw [e] at hmem
      exact hoffm _ (hbd t s hs hs').1 (hbd t s hs hs').2 b b.2.1 hmem
    have hhp : ip.Homotopic (pp.comp (inclDiff F C)) := by
      refine ⟨⟨toCutOpen hCF ⟨fun x : unitInterval × ↥(F \ C) =>
        (1 - (x.1 : ℝ)) • ((ip x.2 : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (x.1 : ℝ) • ((x.2 : EuclideanSpace ℝ (Fin 3)) + ε₀ • ν x.2), by fun_prop⟩ hHp,
        fun b => ?_, fun b => ?_⟩⟩
      · refine Subtype.ext (Subtype.ext ?_)
        simp
      · refine Subtype.ext (Subtype.ext ?_)
        simp [pp]
    have hhm : im.Homotopic (pm.comp (inclDiff F C)) := by
      refine ⟨⟨toCutOpen hCF ⟨fun x : unitInterval × ↥(F \ C) =>
        (1 - (x.1 : ℝ)) • ((im x.2 : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) +
          (x.1 : ℝ) • ((x.2 : EuclideanSpace ℝ (Fin 3)) - ε₀ • ν x.2), by fun_prop⟩ hHm,
        fun b => ?_, fun b => ?_⟩⟩
      · refine Subtype.ext (Subtype.ext ?_)
        simp
      · refine Subtype.ext (Subtype.ext ?_)
        simp [pm]
    exact ⟨FundamentalGroup.eq_abelianizationMap_of_representsLoop pp qp hh hgp
        (hhp.comp (ContinuousMap.Homotopic.refl c)),
      FundamentalGroup.eq_abelianizationMap_of_representsLoop pm qm hh hgm
        (hhm.comp (ContinuousMap.Homotopic.refl c))⟩

end Knot
